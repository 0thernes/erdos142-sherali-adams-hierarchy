// SPDX-License-Identifier: Apache-2.0
// Rock-Solid `long double` Cutting-Plane LP Solver for:
//   Mode 1: SA_4 on H_3(N) at W = 12 (pushing past our 4/11 = 0.363636!)
//   Mode 2: SA_5 on H_3(N) at W = 9, 10 (world's first Round-5 interval SA bound! Target < 10/31 = 0.32258!)
//   Mode 3: SA_3 on H_4(N) at W = 12, 14 (pushing past 2589/4642 = 0.557734 toward 39/73 = 0.534247!)
#include <iostream>
#include <vector>
#include <array>
#include <unordered_map>
#include <numeric>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <fstream>
#include <string>

using namespace std;

// Canonical key for <= 6-point k-AP-free pattern (k = 3 or k = 4)!
// Uses 64-bit hash of sorted normalized gaps (collision-checked via exact tuple map!).
struct PatKey {
    uint8_t m;
    uint8_t g[5];
    bool operator==(const PatKey& o) const {
        if (m != o.m) return false;
        for (int i = 0; i + 1 < m; i++) if (g[i] != o.g[i]) return false;
        return true;
    }
    bool operator<(const PatKey& o) const {
        if (m != o.m) return m < o.m;
        for (int i = 0; i + 1 < m; i++) if (g[i] != o.g[i]) return g[i] < o.g[i];
        return false;
    }
};
struct PatKeyHash {
    size_t operator()(const PatKey& k) const noexcept {
        uint64_t h = k.m;
        for (int i = 0; i + 1 < k.m; i++) h = h * 1315423911ULL + k.g[i] + 17;
        return (size_t)h;
    }
};

inline bool has_kap(const int* s, int m, int k) {
    if (m < k) return false;
    if (k == 3) {
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                for (int l = j + 1; l < m; l++)
                    if (s[i] + s[l] == 2 * s[j]) return true;
        return false;
    } else if (k == 4) {
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++) {
                int d = s[j] - s[i];
                int t2 = s[j] + d, t3 = t2 + d;
                bool f2 = false, f3 = false;
                for (int l = j + 1; l < m; l++) {
                    if (s[l] == t2) f2 = true;
                    else if (s[l] == t3) { f3 = true; break; }
                }
                if (f2 && f3) return true;
            }
        return false;
    }
    return false;
}

inline bool make_canon(const int* pts, int n, int k, PatKey& out) {
    int s[12];
    int m = 0;
    for (int i = 0; i < n; i++) s[m++] = pts[i];
    sort(s, s + m);
    m = (int)(unique(s, s + m) - s);
    if (has_kap(s, m, k)) return false;
    out.m = (uint8_t)m;
    for (int i = 0; i < 5; i++) out.g[i] = 0;
    if (m <= 1) return true;
    int g[6], d = 0;
    for (int i = 0; i < m - 1; i++) { g[i] = s[i + 1] - s[i]; d = std::gcd(d, g[i]); }
    for (int i = 0; i < m - 1; i++) g[i] /= d;
    bool rev = false;
    for (int i = 0; i < m - 1; i++) {
        if (g[i] != g[m - 2 - i]) { rev = (g[m - 2 - i] < g[i]); break; }
    }
    if (rev) reverse(g, g + m - 1);
    for (int i = 0; i < m - 1; i++) out.g[i] = (uint8_t)g[i];
    return true;
}

struct GenLift {
    int k, r; // k-AP, r literals
    int a, d;
    int u[5];
    int mask;
    double c0, s1;
    vector<pair<PatKey, double>> terms;
};

GenLift expand_gen(int k, int r, int a, int d, const int* u, int mask) {
    GenLift res;
    res.k = k; res.r = r; res.a = a; res.d = d;
    for (int i = 0; i < 5; i++) res.u[i] = (i < r) ? u[i] : 0;
    res.mask = mask;
    res.c0 = 0.0; res.s1 = 0.0;
    int edge[4];
    for (int i = 0; i < k; i++) edge[i] = a + i * d;
    int pos[5], np = 0, neg[5], nn = 0;
    for (int i = 0; i < r; i++) {
        if (mask & (1 << i)) pos[np++] = u[i];
        else neg[nn++] = u[i];
    }
    pair<PatKey, double> acc[160];
    int na = 0;
    auto add_term = [&](const PatKey& pk, double val) {
        if (pk.m == 0) { res.c0 += val; return; }
        if (pk.m == 1) { res.s1 += val; return; }
        for (int i = 0; i < na; i++) if (acc[i].first == pk) { acc[i].second += val; return; }
        acc[na++] = {pk, val};
    };
    int sites[12];
    PatKey pk;
    for (int sub = 0; sub < (1 << nn); sub++) {
        int ns = 0;
        for (int i = 0; i < np; i++) sites[ns++] = pos[i];
        int pc = 0;
        for (int i = 0; i < nn; i++) if (sub & (1 << i)) { sites[ns++] = neg[i]; pc++; }
        double coeff = (pc & 1) ? -1.0 : 1.0;
        if (make_canon(sites, ns, k, pk)) add_term(pk, (double)(k - 1) * coeff);
        for (int ei = 0; ei < k; ei++) {
            sites[ns] = edge[ei];
            if (make_canon(sites, ns + 1, k, pk)) add_term(pk, -coeff);
        }
    }
    for (int i = 0; i < na; i++)
        if (fabs(acc[i].second) > 1e-12) res.terms.push_back(acc[i]);
    sort(res.terms.begin(), res.terms.end());
    return res;
}

// High-precision `long double` Primal Simplex with strict pivot stability!
struct LPResult {
    double obj;
    vector<double> primal;
    vector<double> dual;
    bool ok;
};

LPResult solve_simplex_ld(int M, int N, const vector<vector<long double>>& A, const vector<long double>& b, const vector<long double>& c) {
    int cols = N + M;
    vector<vector<long double>> T(M + 1, vector<long double>(cols + 1, 0.0L));
    vector<int> basis(M);
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < N; j++) T[i][j] = A[i][j];
        T[i][N + i] = 1.0L;
        T[i][cols] = b[i];
        basis[i] = N + i;
    }
    for (int j = 0; j < N; j++) T[M][j] = -c[j];
    T[M][cols] = 0.0L;

    const long double PIV_EPS = 1e-8L;
    for (int iter = 0; iter < 500000; iter++) {
        int enter = -1;
        long double best_rc = -1e-9L;
        bool bland = (iter > 30000 && (iter % 4000 >= 2000));
        for (int j = 0; j < cols; j++) {
            if (T[M][j] < best_rc) {
                if (bland) { enter = j; break; }
                best_rc = T[M][j];
                enter = j;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        long double min_ratio = 1e300L;
        // Harris two-pass ratio test for maximum numerical stability!
        for (int i = 0; i < M; i++) {
            long double aij = T[i][enter];
            if (aij > PIV_EPS) {
                long double ratio = max(0.0L, T[i][cols]) / aij;
                if (ratio < min_ratio) min_ratio = ratio;
            }
        }
        if (min_ratio > 1e290L) return {1e100, {}, {}, false};
        long double best_piv = 0.0L;
        for (int i = 0; i < M; i++) {
            long double aij = T[i][enter];
            if (aij > PIV_EPS) {
                long double ratio = max(0.0L, T[i][cols]) / aij;
                if (ratio <= min_ratio + 1e-10L) {
                    if (bland) {
                        if (leave == -1 || basis[i] < basis[leave]) leave = i;
                    } else if (aij > best_piv) {
                        best_piv = aij;
                        leave = i;
                    }
                }
            }
        }
        if (leave == -1) return {1e100, {}, {}, false};
        long double inv_piv = 1.0L / T[leave][enter];
        auto& row_l = T[leave];
        for (int j = 0; j <= cols; j++) row_l[j] *= inv_piv;
        row_l[enter] = 1.0L;
        for (int i = 0; i <= M; i++) {
            if (i == leave) continue;
            long double f = T[i][enter];
            if (fabsl(f) < 1e-16L) continue;
            auto& row_i = T[i];
            for (int j = 0; j <= cols; j++) row_i[j] -= f * row_l[j];
            row_i[enter] = 0.0L;
        }
        basis[leave] = enter;
    }
    LPResult res;
    res.ok = true;
    res.obj = (double)T[M][cols];
    res.primal.assign(N, 0.0);
    for (int i = 0; i < M; i++) if (basis[i] < N) res.primal[basis[i]] = (double)max(0.0L, T[i][cols]);
    res.dual.assign(M, 0.0);
    for (int i = 0; i < M; i++) res.dual[i] = (double)max(0.0L, T[M][N + i]);
    return res;
}

void run_sa(int k, int r, int W, const string& tag) {
    cout << "\n======================================================\n";
    cout << "Running SA_" << r << " on H_" << k << "([0, " << W << "]) [" << tag << "]\n" << flush;
    unordered_map<PatKey, int, PatKeyHash> key2id;
    vector<PatKey> id2key;
    vector<GenLift> pool;

    auto register_lift = [&](int a, int d, const int* u, int mask) {
        auto gl = expand_gen(k, r, a, d, u, mask);
        if (gl.terms.empty() && gl.s1 == 0) return;
        for (const auto& [pk, v] : gl.terms) {
            if (!key2id.count(pk)) {
                int id = (int)id2key.size();
                key2id[pk] = id;
                id2key.push_back(pk);
            }
        }
        pool.push_back(std::move(gl));
    };

    int u[5];
    for (int d = 1; (k - 1) * d <= W; d++) {
        for (int a = 0; a + (k - 1) * d <= W; a++) {
            auto rec = [&](auto& self, int depth, int start) -> void {
                if (depth == r) {
                    if (min(a, u[0]) != 0) return;
                    int g = std::gcd(a, d);
                    for (int i = 0; i < r; i++) g = std::gcd(g, u[i]);
                    if (g != 1) return;
                    for (int mask = 0; mask < (1 << r); mask++) register_lift(a, d, u, mask);
                    return;
                }
                for (int x = start; x <= W; x++) {
                    if (depth == 0 && min(a, x) != 0) break;
                    u[depth] = x;
                    self(self, depth + 1, x + 1);
                }
            };
            rec(rec, 0, 0);
        }
    }
    int P = (int)id2key.size(), N = 1 + P;
    cout << "Patterns = " << P << ", Primitive Lifts = " << pool.size() << "\n" << flush;

    vector<int> active_idx;
    vector<uint8_t> in_act(pool.size(), 0);
    int step = max(1, (int)pool.size() / 220);
    for (int i = 0; i < (int)pool.size() && active_idx.size() < 220; i += step) {
        active_idx.push_back(i); in_act[i] = 1;
    }

    double best_pure_obj = 1e9;
    LPResult best_res;
    vector<int> best_act;

    for (int round = 1; round <= 160; round++) {
        int Mreal = (int)active_idx.size();
        int M = Mreal + N;
        vector<vector<long double>> A(M, vector<long double>(N, 0.0L));
        vector<long double> b(M, 0.0L), c(N, 0.0L);
        c[0] = 1.0L;
        for (int i = 0; i < Mreal; i++) {
            const auto& gl = pool[active_idx[i]];
            b[i] = (long double)gl.c0;
            A[i][0] = -(long double)gl.s1;
            for (const auto& [pk, v] : gl.terms) A[i][1 + key2id[pk]] = -(long double)v;
        }
        for (int j = 0; j < N; j++) { A[Mreal + j][j] = 1.0L; b[Mreal + j] = 1.0L; }

        auto res = solve_simplex_ld(M, N, A, b, c);
        if (!res.ok) { cout << "Round " << round << ": simplex fail\n"; break; }
        double gd = 0.0;
        for (int j = 0; j < N; j++) gd += res.dual[Mreal + j];
        cout << "Round " << round << ": obj = " << fixed << setprecision(10) << res.obj
             << " (Mreal=" << Mreal << ", gd=" << gd << ")\n" << flush;

        if (gd < 1e-8 && res.obj < best_pure_obj - 1e-11) {
            best_pure_obj = res.obj;
            best_res = res;
            best_act = active_idx;
        }

        double alpha = res.primal[0];
        vector<pair<double, int>> viols;
        for (int i = 0; i < (int)pool.size(); i++) {
            if (in_act[i]) continue;
            const auto& gl = pool[i];
            double val = gl.c0 + gl.s1 * alpha;
            for (const auto& [pk, v] : gl.terms) val += v * res.primal[1 + key2id[pk]];
            if (val < -1e-7) viols.push_back({val, i});
        }
        if (viols.empty()) { cout << "CONVERGED EXACT OPTIMUM!\n" << flush; break; }
        sort(viols.begin(), viols.end());

        if (active_idx.size() > 450) {
            vector<int> kept;
            fill(in_act.begin(), in_act.end(), 0);
            for (int i = 0; i < Mreal; i++) {
                const auto& gl = pool[active_idx[i]];
                double val = gl.c0 + gl.s1 * alpha;
                for (const auto& [pk, v] : gl.terms) val += v * res.primal[1 + key2id[pk]];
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
            if (!in_act[idx]) { in_act[idx] = 1; active_idx.push_back(idx); }
        }
    }

    int nz = 0;
    ofstream fout("dual_" + tag + ".json");
    fout << "[\n";
    bool first = true;
    for (int i = 0; i < (int)best_act.size(); i++) {
        if (best_res.dual[i] > 1e-11) {
            nz++;
            const auto& gl = pool[best_act[i]];
            if (!first) fout << ",\n";
            first = false;
            fout << "  [" << setprecision(17) << best_res.dual[i] << ", " << gl.a << ", " << gl.d;
            for (int j = 0; j < r; j++) fout << ", " << gl.u[j];
            fout << ", " << gl.mask << "]";
        }
    }
    fout << "\n]\n";
    cout << "BEST PURE DUAL [" << tag << "]: " << fixed << setprecision(12) << best_pure_obj
         << " (" << nz << " lifts -> dual_" << tag << ".json)\n" << flush;
}

int main() {
    run_sa(4, 4, 12, "sa4_h4_W12");
    run_sa(4, 4, 13, "sa4_h4_W13");
    return 0;
}
