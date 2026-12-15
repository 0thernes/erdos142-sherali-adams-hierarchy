// SPDX-License-Identifier: Apache-2.0
// Monotone Cutting-Plane + New-Pattern Expansion LP Solver for Interval SA_3 Upper Bound on [0, W]
// Target: beat Angle14's 7776/20165 = 0.385618646169 toward lower bound 952/2475 = 0.384646464646!
#include <iostream>
#include <vector>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <numeric>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <fstream>
#include <string>

using namespace std;

inline uint64_t canonical_key(const int* pts, int n) {
    int s[8];
    int m = 0;
    for (int i = 0; i < n; i++) s[m++] = pts[i];
    sort(s, s + m);
    m = unique(s, s + m) - s;
    if (m == 0) return 0ULL;
    if (m == 1) return 1ULL;
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            for (int k = j + 1; k < m; k++)
                if (s[i] + s[k] == 2 * s[j]) return UINT64_MAX;
    if (m == 2) return 2ULL;
    int g[4];
    int d = 0;
    for (int i = 0; i < m - 1; i++) {
        g[i] = s[i + 1] - s[i];
        d = std::gcd(d, g[i]);
    }
    for (int i = 0; i < m - 1; i++) g[i] /= d;
    bool rev = false;
    for (int i = 0; i < m - 1; i++) {
        if (g[i] != g[m - 2 - i]) { rev = (g[m - 2 - i] < g[i]); break; }
    }
    if (rev) reverse(g, g + m - 1);
    if (m == 3) return (3ULL << 48) | ((uint64_t)g[0] << 16) | (uint64_t)g[1];
    if (m == 4) return (4ULL << 48) | ((uint64_t)g[0] << 32) | ((uint64_t)g[1] << 16) | (uint64_t)g[2];
    return UINT64_MAX;
}

struct LiftSpec { int a, d, x, y, z, mask; };

struct SparseLift {
    LiftSpec spec;
    double c0;
    double s1;
    vector<pair<uint64_t, double>> terms;
};

inline uint64_t spec_hash(const LiftSpec& s) {
    return ((((((uint64_t)s.a << 8) | s.d) << 8 | s.x) << 8 | s.y) << 8 | s.z) << 4 | s.mask;
}

SparseLift expand_lift(int a, int d, int x, int y, int z, int mask) {
    SparseLift res;
    res.spec = {a, d, x, y, z, mask};
    res.c0 = 0.0;
    res.s1 = 0.0;
    int edge[3] = {a, a + d, a + 2 * d};
    int u[3] = {x, y, z};
    int pos[3], np = 0, neg[3], nn = 0;
    for (int i = 0; i < 3; i++) {
        if (mask & (1 << i)) pos[np++] = u[i];
        else neg[nn++] = u[i];
    }
    pair<uint64_t, double> acc[32];
    int na = 0;
    auto add_term = [&](uint64_t key, double val) {
        if (key == UINT64_MAX) return;
        if (key == 0ULL) { res.c0 += val; return; }
        if (key == 1ULL) { res.s1 += val; return; }
        for (int i = 0; i < na; i++) {
            if (acc[i].first == key) { acc[i].second += val; return; }
        }
        acc[na++] = {key, val};
    };
    int sites[8];
    for (int sub = 0; sub < (1 << nn); sub++) {
        int ns = 0;
        for (int i = 0; i < np; i++) sites[ns++] = pos[i];
        int r = 0;
        for (int i = 0; i < nn; i++) {
            if (sub & (1 << i)) { sites[ns++] = neg[i]; r++; }
        }
        double coeff = (r & 1) ? -1.0 : 1.0;
        add_term(canonical_key(sites, ns), 2.0 * coeff);
        for (int ei = 0; ei < 3; ei++) {
            sites[ns] = edge[ei];
            add_term(canonical_key(sites, ns + 1), -coeff);
        }
    }
    for (int i = 0; i < na; i++) {
        if (fabs(acc[i].second) > 1e-12) res.terms.push_back(acc[i]);
    }
    sort(res.terms.begin(), res.terms.end());
    return res;
}

// Fast Primal Simplex: Maximize c^T x s.t. A x <= b, x >= 0 (b >= 0 guaranteed since c0 in {0, 2}!)
struct LPResult {
    double obj;
    vector<double> primal;
    vector<double> dual;
    bool ok;
};

LPResult solve_primal_simplex(int M, int N, const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
    int cols = N + M;
    vector<vector<double>> T(M + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(M);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < N; j++) T[i][j] = A[i][j];
        T[i][N + i] = 1.0;
        T[i][cols] = b[i];
        basis[i] = N + i;
    }
    for (int j = 0; j < N; j++) T[M][j] = -c[j];
    T[M][cols] = 0.0;

    const double EPS = 1e-10;
    for (int iter = 0; iter < 300000; iter++) {
        int enter = -1;
        double best_rc = -1e-9;
        bool bland = (iter > 20000 && (iter % 3000 >= 1500));
        for (int j = 0; j < cols; j++) {
            if (T[M][j] < best_rc) {
                if (bland) { enter = j; break; }
                best_rc = T[M][j];
                enter = j;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double min_ratio = 1e300;
        for (int i = 0; i < M; i++) {
            double aij = T[i][enter];
            if (aij > EPS) {
                double ratio = T[i][cols] / aij;
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (leave == -1 || basis[i] < basis[leave]))) {
                    min_ratio = ratio;
                    leave = i;
                }
            }
        }
        if (leave == -1) return {1e100, {}, {}, false};
        double inv_piv = 1.0 / T[leave][enter];
        auto& row_l = T[leave];
        for (int j = 0; j <= cols; j++) row_l[j] *= inv_piv;
        row_l[enter] = 1.0;
        for (int i = 0; i <= M; i++) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            auto& row_i = T[i];
            for (int j = 0; j <= cols; j++) row_i[j] -= f * row_l[j];
            row_i[enter] = 0.0;
        }
        basis[leave] = enter;
    }

    LPResult res;
    res.ok = true;
    res.obj = T[M][cols];
    res.primal.assign(N, 0.0);
    for (int i = 0; i < M; i++) if (basis[i] < N) res.primal[basis[i]] = max(0.0, T[i][cols]);
    res.dual.assign(M, 0.0);
    for (int i = 0; i < M; i++) res.dual[i] = max(0.0, T[M][N + i]);
    return res;
}

int main(int argc, char** argv) {
    int W = (argc > 1) ? stoi(argv[1]) : 36;
    cout << "=== SA_3 Monotone Cutting-Plane + Pattern-Expansion LP Solver on [0, " << W << "] ===\n";

    // Build ALL primitive lifts on [0, W] into a compact pool (overlap >= 1 + small 0-overlap)
    // Wait: first test how many lifts exist at W and store a rich subset of lifts!
    vector<LiftSpec> seed_specs = {
        {1,4,0,6,8,0},{0,5,2,3,9,7},{6,3,0,8,12,6},{0,11,6,10,18,0},{12,2,0,11,14,7},
        {6,5,0,8,16,4},{22,1,0,12,24,4},{4,7,0,12,14,0},{8,3,0,7,14,4},{0,6,3,7,9,0},
        {14,2,0,9,18,4},{3,3,0,4,9,7},{2,5,0,3,9,0},{0,5,2,3,9,0},{0,12,1,3,24,7},
        {6,3,0,8,9,7},{0,3,2,5,6,7},{5,2,0,7,14,2},{0,15,12,16,18,0},{5,1,0,6,12,2},
        {2,1,0,1,2,4},{0,10,11,14,16,0},{2,3,0,5,10,2},{6,1,0,4,8,4},{3,3,0,2,9,7},
        {0,7,7,8,12,7},{6,3,0,3,4,0},{2,2,0,1,6,5},{0,15,21,23,24,0},{0,9,10,12,18,7},
        {6,1,0,2,8,7},{2,6,0,7,14,4},{0,9,12,16,18,5},{1,3,0,4,8,2},{2,3,0,6,8,7}
    };
    vector<SparseLift> active;
    unordered_set<uint64_t> in_act;
    auto add_lift = [&](const SparseLift& sl) {
        uint64_t h = spec_hash(sl.spec);
        if (in_act.insert(h).second) active.push_back(sl);
    };
    for (auto& sp : seed_specs) add_lift(expand_lift(sp.a, sp.d, sp.x, sp.y, sp.z, sp.mask));

    // Also seed with lifts touching pattern (2, 9, 12) = {0, 2, 11, 23}!
    // Look! Specifically look for lifts on [0, W] that have POSITIVE coeff on (2, 9, 12) or touch any 3-pt subset of it!
    int p_res[4] = {0, 2, 11, 23};
    uint64_t res_key = canonical_key(p_res, 4);

    // Pre-enumerate ALL candidate lifts with overlap >= 1 on [0, W] (and 0-overlap on [0, 22])?
    // Even better: scan on-the-fly, AND collect lifts that either:
    //  (A) are violated with all positive-coeff patterns already in key2id, OR
    //  (B) touch `res_key` (or any currently-slack/dual-positive residual pattern) with POSITIVE coeff!
    // Wait: what if we first add ALL lifts on [0, W] with overlap >= 2 that touch `res_key` (2, 9, 12)?
    int touched_res = 0;
    for (int d = 1; 2 * d <= W; d++) {
        for (int a = 0; a + 2 * d <= W; a++) {
            int e[3] = {a, a + d, a + 2 * d};
            for (int ei = 0; ei < 3; ei++) {
                int p0 = e[ei];
                for (int u1 = 0; u1 <= W; u1++) {
                    if (u1 == p0) continue;
                    for (int u2 = u1 + 1; u2 <= W; u2++) {
                        if (u2 == p0) continue;
                        int x = p0, y = u1, z = u2;
                        if (x > y) swap(x, y);
                        if (y > z) swap(y, z);
                        if (x > y) swap(x, y);
                        if (min(a, x) != 0) continue;
                        bool earlier = false;
                        for (int ej = 0; ej < ei; ej++) if (e[ej] == x || e[ej] == y || e[ej] == z) earlier = true;
                        if (earlier) continue;
                        if (std::gcd(std::gcd(a, d), std::gcd(x, std::gcd(y, z))) != 1) continue;
                        // Quick filter: does {a,a+d,a+2d,x,y,z} have at least 4 distinct points?
                        for (int mask = 0; mask < 8; mask++) {
                            auto sl = expand_lift(a, d, x, y, z, mask);
                            for (auto& [k, v] : sl.terms) {
                                if (k == res_key && v > 0 && touched_res < 300) {
                                    add_lift(sl);
                                    touched_res++;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "Initial active lifts (35 seed + " << touched_res << " lifts giving +coeff on (2,9,12)): " << active.size() << "\n";

    auto solve_active = [&](const vector<SparseLift>& act) -> tuple<LPResult, vector<uint64_t>, unordered_map<uint64_t, int>> {
        unordered_map<uint64_t, int> key2id;
        vector<uint64_t> id2key;
        for (const auto& sl : act) {
            for (const auto& [k, v] : sl.terms) {
                if (!key2id.count(k)) {
                    int id = (int)id2key.size();
                    key2id[k] = id;
                    id2key.push_back(k);
                }
            }
        }
        int M = (int)act.size();
        int N = 1 + (int)id2key.size();
        vector<vector<double>> A(M, vector<double>(N, 0.0));
        vector<double> b(M, 0.0);
        vector<double> c(N, 0.0);
        c[0] = 1.0;
        for (int i = 0; i < M; i++) {
            b[i] = act[i].c0;
            A[i][0] = -act[i].s1;
            for (const auto& [k, v] : act[i].terms) A[i][1 + key2id[k]] = -v;
        }
        auto res = solve_primal_simplex(M, N, A, b, c);
        return {res, id2key, key2id};
    };

    double best_obj = 1.0;
    vector<SparseLift> best_active;
    LPResult best_res;

    for (int round = 1; round <= 15; round++) {
        auto [res, id2key, key2id] = solve_active(active);
        if (!res.ok) { cout << "LP failed at round " << round << "\n"; break; }
        cout << "Round " << round << ": obj = " << fixed << setprecision(10) << res.obj
             << " (active=" << active.size() << ", patterns=" << id2key.size() << ")\n";
        if (res.obj < best_obj - 1e-11) {
            best_obj = res.obj;
            best_active = active;
            best_res = res;
        }
        if (active.size() > 950) {
            // Keep all dual-positive + tight lifts (slack < 1e-6), never drop below 200
            vector<SparseLift> kept;
            in_act.clear();
            for (int i = 0; i < (int)active.size(); i++) {
                double val = active[i].c0 + active[i].s1 * res.primal[0];
                for (auto& [k, v] : active[i].terms) val += v * res.primal[1 + key2id[k]];
                if (res.dual[i] > 1e-12 || val < 1e-6) {
                    in_act.insert(spec_hash(active[i].spec));
                    kept.push_back(active[i]);
                }
            }
            cout << "  Pruned slack-only cuts: " << active.size() << " -> " << kept.size() << "\n";
            active = std::move(kept);
        }

        double alpha = res.primal[0];
        struct Cand { double viol; int nnew; SparseLift sl; };
        vector<Cand> cands;

        auto check_spec = [&](int a, int d, int x, int y, int z, int mask) {
            LiftSpec sp = {a, d, x, y, z, mask};
            if (in_act.count(spec_hash(sp))) return;
            auto sl = expand_lift(a, d, x, y, z, mask);
            double val = sl.c0 + sl.s1 * alpha;
            int nnew_pos = 0;
            for (const auto& [k, v] : sl.terms) {
                auto it = key2id.find(k);
                if (it != key2id.end()) val += v * res.primal[1 + it->second];
                else if (v > 0) nnew_pos++;
            }
            if (nnew_pos == 0 && val < -1e-6) {
                cands.push_back({val, 0, std::move(sl)});
            }
        };

        // Scan ALL overlap >= 1 lifts on [0, W]
        for (int d = 1; 2 * d <= W; d++) {
            for (int a = 0; a + 2 * d <= W; a++) {
                int e[3] = {a, a + d, a + 2 * d};
                for (int ei = 0; ei < 3; ei++) {
                    int p0 = e[ei];
                    for (int u1 = 0; u1 <= W; u1++) {
                        if (u1 == p0) continue;
                        for (int u2 = u1 + 1; u2 <= W; u2++) {
                            if (u2 == p0) continue;
                            int x = p0, y = u1, z = u2;
                            if (x > y) swap(x, y);
                            if (y > z) swap(y, z);
                            if (x > y) swap(x, y);
                            if (min(a, x) != 0) continue;
                            bool earlier = false;
                            for (int ej = 0; ej < ei; ej++) if (e[ej] == x || e[ej] == y || e[ej] == z) earlier = true;
                            if (earlier) continue;
                            if (std::gcd(std::gcd(a, d), std::gcd(x, std::gcd(y, z))) != 1) continue;
                            for (int mask = 0; mask < 8; mask++) check_spec(a, d, x, y, z, mask);
                        }
                    }
                }
            }
        }
        // Also scan 0-overlap lifts up to min(W, 28) with mask in {0, 7} and up to 22 with all masks!
        int W0 = min(W, 24);
        for (int d = 1; 2 * d <= W; d++) {
            for (int a = 0; a + 2 * d <= W; a++) {
                int ms = (a + 2 * d <= W0) ? W0 : min(W, 30);
                bool allm = (a + 2 * d <= 20);
                if (!allm && d > 15) continue;
                for (int x = 0; x <= ms; x++) {
                    if (min(a, x) != 0) continue;
                    if (x == a || x == a + d || x == a + 2 * d) continue;
                    for (int y = x + 1; y <= ms; y++) {
                        if (y == a || y == a + d || y == a + 2 * d) continue;
                        for (int z = y + 1; z <= ms; z++) {
                            if (z == a || z == a + d || z == a + 2 * d) continue;
                            if (std::gcd(std::gcd(a, d), std::gcd(x, std::gcd(y, z))) != 1) continue;
                            if (allm) {
                                for (int mask = 0; mask < 8; mask++) check_spec(a, d, x, y, z, mask);
                            } else {
                                check_spec(a, d, x, y, z, 0);
                                check_spec(a, d, x, y, z, 7);
                            }
                        }
                    }
                }
            }
        }

        cout << "  Found " << cands.size() << " violated lifts";
        if (cands.empty()) { cout << " -> CONVERGED!\n"; break; }
        sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) { return a.viol < b.viol; });
        cout << " (most violated = " << cands[0].viol << ")\n";
        int added = 0;
        for (int i = 0; i < (int)cands.size() && added < 80; i++) {
            if (in_act.insert(spec_hash(cands[i].sl.spec)).second) {
                active.push_back(std::move(cands[i].sl));
                added++;
            }
        }
        if (added == 0) break;
    }

    cout << "\n=== BEST SA_3 BOUND ON [0, " << W << "] ===\n";
    cout << "Best = " << fixed << setprecision(12) << best_obj
         << " (Angle14 = " << (7776.0 / 20165.0) << ", delta = " << (best_obj - 7776.0 / 20165.0) << ")\n";
    int nz = 0;
    ofstream fout("sa3_best_dual_W" + to_string(W) + ".json");
    fout << "[\n";
    bool first = true;
    for (int i = 0; i < (int)best_active.size(); i++) {
        if (best_res.dual[i] > 1e-11) {
            nz++;
            const auto& sp = best_active[i].spec;
            if (!first) fout << ",\n";
            first = false;
            fout << "  [" << setprecision(17) << best_res.dual[i] << ", "
                 << sp.a << ", " << sp.d << ", " << sp.x << ", " << sp.y << ", " << sp.z << ", " << sp.mask << "]";
        }
    }
    fout << "\n]\n";
    cout << "Non-zero dual lifts: " << nz << "\n";
    return 0;
}
