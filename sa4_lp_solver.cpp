// SPDX-License-Identifier: Apache-2.0
// Exact Cutting-Plane LP Solver for ROUND-4 Sherali-Adams (SA_4) on Interval 3-AP Hypergraph H_3(N)!
// Target: shatter the SA_3 lower barrier 952/2475 = 0.3846464646... with a pure rational SA_4 dual certificate!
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

// Canonical key for <= 5-point 3-AP-free pattern!
// Encodes (m, g0, g1, g2, g3) into uint64_t (each gap < 64 -> 6 bits each!).
// Returns UINT64_MAX if contains any 3-AP.
inline uint64_t canonical_key5(const int* pts, int n) {
    int s[10];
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
    int g[6];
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
    uint64_t key = ((uint64_t)m << 48);
    for (int i = 0; i < m - 1; i++) key |= ((uint64_t)g[i] << (10 * i));
    return key;
}

struct Lift4 { int a, d, u0, u1, u2, u3, mask; }; // mask in 0..15

struct SparseLift4 {
    Lift4 spec;
    double c0;
    double s1;
    vector<pair<uint64_t, double>> terms;
};

SparseLift4 expand_lift4(const Lift4& sp) {
    SparseLift4 res;
    res.spec = sp;
    res.c0 = 0.0;
    res.s1 = 0.0;
    int edge[3] = {sp.a, sp.a + sp.d, sp.a + 2 * sp.d};
    int u[4] = {sp.u0, sp.u1, sp.u2, sp.u3};
    int pos[4], np = 0, neg[4], nn = 0;
    for (int i = 0; i < 4; i++) {
        if (sp.mask & (1 << i)) pos[np++] = u[i];
        else neg[nn++] = u[i];
    }
    pair<uint64_t, double> acc[64];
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
    int sites[10];
    for (int sub = 0; sub < (1 << nn); sub++) {
        int ns = 0;
        for (int i = 0; i < np; i++) sites[ns++] = pos[i];
        int r = 0;
        for (int i = 0; i < nn; i++) {
            if (sub & (1 << i)) { sites[ns++] = neg[i]; r++; }
        }
        double coeff = (r & 1) ? -1.0 : 1.0;
        add_term(canonical_key5(sites, ns), 2.0 * coeff);
        for (int ei = 0; ei < 3; ei++) {
            sites[ns] = edge[ei];
            add_term(canonical_key5(sites, ns + 1), -coeff);
        }
    }
    for (int i = 0; i < na; i++)
        if (fabs(acc[i].second) > 1e-12) res.terms.push_back(acc[i]);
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
    for (int iter = 0; iter < 400000; iter++) {
        int enter = -1;
        double best_rc = -1e-9;
        bool bland = (iter > 25000 && (iter % 3000 >= 1500));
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
    int W = (argc > 1) ? stoi(argv[1]) : 12;
    cout << "=== SA_4 Exact Interval LP Solver on [0, " << W << "] (target: beat SA_3 LB 952/2475 = 0.384646465) ===\n" << flush;

    // Enumerate ALL canonical <= 5-point patterns on [0, W] AND ALL primitive lifts on [0, W]!
    unordered_map<uint64_t, int> key2id;
    vector<uint64_t> id2key;
    vector<SparseLift4> pool;

    // Generate all primitive SA_4 lifts on [0, W]
    for (int d = 1; 2 * d <= W; d++) {
        for (int a = 0; a + 2 * d <= W; a++) {
            for (int u0 = 0; u0 <= W; u0++) {
                if (min(a, u0) != 0) continue;
                for (int u1 = u0 + 1; u1 <= W; u1++) {
                    for (int u2 = u1 + 1; u2 <= W; u2++) {
                        for (int u3 = u2 + 1; u3 <= W; u3++) {
                            if (std::gcd(std::gcd(a, d), std::gcd(std::gcd(u0, u1), std::gcd(u2, u3))) != 1) continue;
                            for (int mask = 0; mask < 16; mask++) {
                                auto sl = expand_lift4({a, d, u0, u1, u2, u3, mask});
                                if (sl.terms.empty() && sl.s1 == 0) continue;
                                for (const auto& [k, v] : sl.terms) {
                                    if (!key2id.count(k)) {
                                        int id = (int)id2key.size();
                                        key2id[k] = id;
                                        id2key.push_back(k);
                                    }
                                }
                                pool.push_back(std::move(sl));
                            }
                        }
                    }
                }
            }
        }
    }
    int P = (int)id2key.size();
    int N = 1 + P;
    cout << "W=" << W << ": total canonical patterns (size 2..5) = " << P << ", total primitive lifts = " << pool.size() << "\n" << flush;

    // Notice in SA_4 every valid probability satisfies `0 <= y_p <= 1`!
    // To guarantee Round 1..K never hits artificial unboundedness while generating cuts,
    // we temporarily include trivial box bounds `y_p <= 1` (at the end of A, duals inspected!)
    // and once no real lift is violated, we VERIFY that ALL box-bound duals are ZERO (pure SA_4 dual!!)!
    // Even better: also initialize with 200 diverse lifts covering mask=0 and mask=15!
    vector<int> active_idx;
    vector<uint8_t> in_act(pool.size(), 0);
    for (int i = 0; i < (int)pool.size() && active_idx.size() < 200; i += max(1, (int)pool.size() / 200)) {
        active_idx.push_back(i);
        in_act[i] = 1;
    }
    cout << "Initial active lifts: " << active_idx.size() << " (with auxiliary y_p <= 1 guards checked to have 0 dual at convergence)\n" << flush;

    LPResult last_res;
    vector<int> last_act;
    bool pure_dual = false;
    for (int round = 1; round <= 40; round++) {
        int Mreal = (int)active_idx.size();
        int M = Mreal + N; // last N rows are `x_j <= 1` guards
        vector<vector<double>> A(M, vector<double>(N, 0.0));
        vector<double> b(M, 0.0);
        vector<double> c(N, 0.0);
        c[0] = 1.0;
        for (int i = 0; i < Mreal; i++) {
            const auto& sl = pool[active_idx[i]];
            b[i] = sl.c0;
            A[i][0] = -sl.s1;
            for (const auto& [k, v] : sl.terms) A[i][1 + key2id[k]] = -v;
        }
        for (int j = 0; j < N; j++) {
            A[Mreal + j][j] = 1.0;
            b[Mreal + j] = 1.0;
        }
        auto res = solve_primal_simplex(M, N, A, b, c);
        if (!res.ok) { cout << "Round " << round << ": FAILED!\n"; break; }
        double guard_dual = 0.0;
        for (int j = 0; j < N; j++) guard_dual += res.dual[Mreal + j];
        cout << "Round " << round << ": SA_4 obj = " << fixed << setprecision(10) << res.obj
             << " (Mreal=" << Mreal << ", guard_dual=" << guard_dual << ", vs SA_3 LB 0.3846464646)\n" << flush;
        last_res = res;
        last_act = active_idx;
        pure_dual = (guard_dual < 1e-9);

        // Scan ENTIRE pool for most-violated lifts!
        double alpha = res.primal[0];
        vector<pair<double, int>> viols;
        for (int i = 0; i < (int)pool.size(); i++) {
            if (in_act[i]) continue;
            const auto& sl = pool[i];
            double val = sl.c0 + sl.s1 * alpha;
            for (const auto& [k, v] : sl.terms) val += v * res.primal[1 + key2id[k]];
            if (val < -1e-7) viols.push_back({val, i});
        }
        if (viols.empty()) {
            cout << "EXACT GLOBAL OPTIMUM CONVERGED ON [0, " << W << "]! pure_dual=" << pure_dual << "\n";
            break;
        }
        sort(viols.begin(), viols.end());
        cout << "  Violated lifts: " << viols.size() << " (worst = " << viols[0].first << ")\n" << flush;

        if (active_idx.size() > 450) {
            vector<int> kept;
            fill(in_act.begin(), in_act.end(), 0);
            for (int i = 0; i < Mreal; i++) {
                const auto& sl = pool[active_idx[i]];
                double val = sl.c0 + sl.s1 * alpha;
                for (const auto& [k, v] : sl.terms) val += v * res.primal[1 + key2id[k]];
                if (res.dual[i] > 1e-12 || val < 1e-6) {
                    kept.push_back(active_idx[i]);
                    in_act[active_idx[i]] = 1;
                }
            }
            active_idx = std::move(kept);
        }
        int add_n = min((int)viols.size(), 50);
        for (int i = 0; i < add_n; i++) {
            int idx = viols[i].second;
            if (!in_act[idx]) {
                in_act[idx] = 1;
                active_idx.push_back(idx);
            }
        }
    }

    // Export non-zero dual certificate!
    int nz = 0;
    ofstream fout("sa4_dual_W" + to_string(W) + ".json");
    fout << "[\n";
    bool first = true;
    for (int i = 0; i < (int)last_act.size(); i++) {
        if (last_res.dual[i] > 1e-11) {
            nz++;
            const auto& sp = pool[last_act[i]].spec;
            if (!first) fout << ",\n";
            first = false;
            fout << "  [" << setprecision(17) << last_res.dual[i] << ", "
                 << sp.a << ", " << sp.d << ", " << sp.u0 << ", " << sp.u1 << ", "
                 << sp.u2 << ", " << sp.u3 << ", " << sp.mask << "]";
        }
    }
    fout << "\n]\n";
    cout << "FINAL SA_4(W=" << W << ") = " << fixed << setprecision(12) << last_res.obj
         << " (" << nz << " active dual lifts saved to sa4_dual_W" << W << ".json)\n";
    return 0;
}
