// SPDX-License-Identifier: Apache-2.0
// Fast Bounded-Difference Open Frontier Explorer (k=10 D=7..12, k=9 D=10..12, k=8 D=11..12, k=6 D=12)
// Exact periodic maximizer search + positive-prefix DP upper bound certificate generator!
#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <numeric>

using namespace std;

// Check if period-p binary word (vector<uint8_t> w of len p) avoids k-APs of step 1..D on Z!
bool periodic_legal(const vector<uint8_t>& w, int k, int D) {
    int p = (int)w.size();
    for (int a = 0; a < p; a++) {
        if (!w[a]) continue;
        for (int d = 1; d <= D; d++) {
            bool all1 = true;
            for (int j = 1; j < k; j++) {
                if (!w[(a + j * d) % p]) { all1 = false; break; }
            }
            if (all1) return false;
        }
    }
    return true;
}

// Fast exact positive-prefix score search for (k, D, num/den) when (k-1)*D <= 64 (uint64_t suffix)!
// Checks whether `den * m - num * n <= C` for ALL finite legal words!
// Returns (proved, max_score, visited_nodes, witness_word_len, witness_weight)
struct PrefixResult {
    bool proved;
    int max_score;
    long long nodes;
    int best_n, best_m;
};

PrefixResult check_upper_u64(int k, int D, int p, int q, long long node_limit = 30000000LL) {
    int W = (k - 1) * D;
    // Mask of last W bits: bit 0 is most recent letter (pos n-1), bit j is pos n-1-j.
    // Adding a '1' at pos n is forbidden iff for some d in 1..D, bits d-1, 2d-1, ..., (k-1)d-1 are ALL 1!
    vector<uint64_t> forbid_masks(D);
    for (int d = 1; d <= D; d++) {
        uint64_t m = 0;
        for (int j = 1; j < k; j++) m |= (1ULL << (j * d - 1));
        forbid_masks[d - 1] = m;
    }
    uint64_t keep_mask = (W == 64) ? ~0ULL : ((1ULL << W) - 1ULL);

    // Best seen score for each suffix state (memoized positive-prefix DAG/BFS!)
    // Actually BFS/DFS with `best[suffix]`: if we reach `suffix` with score <= best[suffix], prune!
    // Wait: in DFS, if we later reach `suffix` with a STRICTLY HIGHER score, we re-explore;
    // EVEN BETTER: Dijkstra / Bellman-Ford? No, positive-prefix words with score > 0!
    // If `p/q` is STRICTLY GREATER than or EQUAL to true beta_k(D) and there are NO positive-score cycles,
    // simple DFS with `seen[suffix] = max_score_expanded` terminates with `max_score` ONLY if every
    // zero-score cycle is also pruned (score <= best[suffix] prunes zero-score cycles cleanly!!).
    // WAIT: verify soundness of `if (score <= best[suffix]) return`!
    //   Suppose a shortest counterexample to `score <= C` exists (minimum length n).
    //   Every proper prefix has score > 0 (otherwise drop nonpositive prefix -> shorter counterexample!).
    //   Can the DFS prune a prefix `u` because an EARLIER-visited prefix `v` had SAME W-bit suffix and score(v) >= score(u)?
    //   IF we use BFS (shortest-length first!), then `len(v) <= len(u)`! Replacing prefix `u` by `v` in the
    //   counterexample yields a legal word of length <= n with score >= score(counterexample) —
    //   strictly shorter if len(v) < len(u), or same length with same suffix!
    //   WAIT: if len(v) == len(u) and score(v) >= score(u), replacing `u` by `v` still reaches a counterexample of length n,
    //   which IS explored from `v`!
    //   THEREFORE **LAYER-BY-LAYER BFS WITH `best_score[suffix]` IS 100% SOUND AND COMPLETE!**
    unordered_map<uint64_t, int> best;
    best.reserve(1 << 20);

    struct State { uint64_t suf; int score; };
    vector<State> cur, nxt;
    // Start at length 1 with letter '1' (score = q - p > 0)
    cur.push_back({1ULL, q - p});
    best[1ULL] = q - p;

    int max_score = q - p;
    int best_n = 1, best_m = 1;
    long long nodes = 1;

    for (int len = 1; !cur.empty(); len++) {
        nxt.clear();
        for (const auto& st : cur) {
            // Check if stale (higher score already found for this suffix at same/earlier layer)
            if (st.score < best[st.suf]) continue;
            // Branch 1: append '0' (always legal, new score = st.score - p)
            int s0 = st.score - p;
            if (s0 > 0) {
                uint64_t ns0 = (st.suf << 1) & keep_mask;
                auto it = best.find(ns0);
                if (it == best.end() || s0 > it->second) {
                    best[ns0] = s0;
                    nxt.push_back({ns0, s0});
                    nodes++;
                }
            }
            // Branch 2: append '1' (legal iff no forbid_mask is a subset of st.suf)
            bool ok1 = true;
            for (uint64_t fm : forbid_masks) {
                if ((st.suf & fm) == fm) { ok1 = false; break; }
            }
            if (ok1) {
                int s1 = st.score + q - p;
                if (s1 > max_score) {
                    max_score = s1;
                    best_n = len + 1;
                    best_m = (s1 + p * (len + 1)) / q;
                }
                uint64_t ns1 = ((st.suf << 1) | 1ULL) & keep_mask;
                auto it = best.find(ns1);
                if (it == best.end() || s1 > it->second) {
                    best[ns1] = s1;
                    nxt.push_back({ns1, s1});
                    nodes++;
                }
            }
            if (nodes > node_limit) return {false, max_score, nodes, best_n, best_m};
        }
        cur.swap(nxt);
    }
    return {true, max_score, nodes, best_n, best_m};
}

// Also support (k-1)*D <= 128 via __uint128_t!
struct U128Hash {
    size_t operator()(__uint128_t x) const noexcept {
        uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return (size_t)lo;
    }
};

PrefixResult check_upper_u128(int k, int D, int p, int q, long long node_limit = 20000000LL) {
    int W = (k - 1) * D;
    vector<__uint128_t> forbid_masks(D);
    for (int d = 1; d <= D; d++) {
        __uint128_t m = 0;
        for (int j = 1; j < k; j++) m |= ((__uint128_t)1 << (j * d - 1));
        forbid_masks[d - 1] = m;
    }
    __uint128_t keep_mask = (W == 128) ? ~((__uint128_t)0) : (((__uint128_t)1 << W) - 1);

    unordered_map<__uint128_t, int, U128Hash> best;
    best.reserve(1 << 20);
    struct State { __uint128_t suf; int score; };
    vector<State> cur, nxt;
    cur.push_back({1, q - p});
    best[1] = q - p;

    int max_score = q - p;
    int best_n = 1, best_m = 1;
    long long nodes = 1;

    for (int len = 1; !cur.empty(); len++) {
        nxt.clear();
        for (const auto& st : cur) {
            if (st.score < best[st.suf]) continue;
            int s0 = st.score - p;
            if (s0 > 0) {
                __uint128_t ns0 = (st.suf << 1) & keep_mask;
                auto it = best.find(ns0);
                if (it == best.end() || s0 > it->second) {
                    best[ns0] = s0;
                    nxt.push_back({ns0, s0});
                    nodes++;
                }
            }
            bool ok1 = true;
            for (__uint128_t fm : forbid_masks) {
                if ((st.suf & fm) == fm) { ok1 = false; break; }
            }
            if (ok1) {
                int s1 = st.score + q - p;
                if (s1 > max_score) {
                    max_score = s1;
                    best_n = len + 1;
                    best_m = (s1 + p * (len + 1)) / q;
                }
                __uint128_t ns1 = ((st.suf << 1) | 1) & keep_mask;
                auto it = best.find(ns1);
                if (it == best.end() || s1 > it->second) {
                    best[ns1] = s1;
                    nxt.push_back({ns1, s1});
                    nodes++;
                }
            }
            if (nodes > node_limit) return {false, max_score, nodes, best_n, best_m};
        }
        cur.swap(nxt);
    }
    return {true, max_score, nodes, best_n, best_m};
}

// Find greedy/periodic lower bound for (k, D)
void probe_cell(int k, int D) {
    cout << "\n--- Probing (k=" << k << ", D=" << D << ", W=" << (k-1)*D << ") ---\n" << flush;
    // Quick periodic witness check: simple block patterns & greedy periodic words of period P in D+1..60
    int best_p = 0, best_q = 1;
    vector<uint8_t> best_w;
    for (int q = D + 1; q <= 80; q++) {
        // Try standard k-ary / greedy pattern: put 1s whenever legal cyclically!
        vector<uint8_t> w(q, 0);
        int ones = 0;
        for (int i = 0; i < q; i++) {
            w[i] = 1;
            if (periodic_legal(w, k, D)) ones++;
            else w[i] = 0;
        }
        if (ones * best_q > best_p * q) { best_p = ones; best_q = q; best_w = w; }
        // Also try block-of-(k-1) pattern
        vector<uint8_t> w2(q, 1);
        for (int i = k - 1; i < q; i += k) w2[i] = 0;
        if (periodic_legal(w2, k, D)) {
            int c2 = 0; for (auto x : w2) c2 += x;
            if (c2 * best_q > best_p * q) { best_p = c2; best_q = q; best_w = w2; }
        }
    }
    int g = std::gcd(best_p, best_q);
    best_p /= g; best_q /= g;
    cout << "  Periodic LB: " << best_p << "/" << best_q << " = " << (double)best_p / best_q
         << " (period=" << best_w.size() << ")\n" << flush;

    // Test if that exact LB is ALREADY MATCHED by positive-prefix BFS!
    auto res = ((k - 1) * D <= 64)
        ? check_upper_u64(k, D, best_p, best_q, 15000000LL)
        : check_upper_u128(k, D, best_p, best_q, 12000000LL);
    cout << "  Upper test at " << best_p << "/" << best_q << ": proved=" << res.proved
         << ", max_score=" << res.max_score << " (n=" << res.best_n << ", m=" << res.best_m
         << "), nodes=" << res.nodes << "\n" << flush;
    if (res.proved) {
        cout << "  *** EXACT CLOSED CELL: beta_" << k << "(" << D << ") = " << best_p << "/" << best_q
             << " (q*f <= p*n + " << res.max_score << ") ***\n" << flush;
        cout << "  Witness word: ";
        for (auto b : best_w) cout << (int)b;
        cout << "\n" << flush;
    }
}

int main() {
    // Test all immediate open frontier cells beyond Finite.md (226 cells):
    // k=10 stops at D=6 -> test D=7, 8, 9, 10!
    // k=9 stops at D=9 -> test D=10, 11!
    // k=8 stops at D=10 -> test D=11, 12!
    // k=11 is COMPLETELY UNEXPLORED past Raff-Zeilberger! Test k=11 D=5..8!
    probe_cell(10, 7);
    probe_cell(10, 8);
    probe_cell(10, 9);
    probe_cell(9, 10);
    probe_cell(8, 11);
    return 0;
}
