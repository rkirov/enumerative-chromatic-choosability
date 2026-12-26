// Exact collision-entropy certificates for B+ at four. See PlusCores.md.
// g++ -O3 -std=c++17 check_bplus_four.cpp -o /tmp/check_bplus_four
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions are part of the proof
#endif
using namespace std;

namespace {
using Int = int64_t;
using Masks = vector<int>;
constexpr int n = 7, cells = 1 << (2*n);
constexpr Int total = Int(1) << 42;
constexpr int bit(int i) { return 1 << i; }
// c,d,e,f,g,a,b
constexpr int edges[][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},
                            {2,5},{2,6},{3,5},{4,6},{5,6}};
int neighbours[128], image[4][128];
int lists[n][4], count_by_size[29];
struct Cell {
    int code;
    unsigned char digit[n];
    double proposal;
};
Cell proper[cells];
int size_of_support;
Int mass[cells];

void colour(int v, int code, int used[]) {
    if (v == n) {
        auto &c = proper[size_of_support++];
        c.code = code;
        c.proposal = 1;
        for (int i=0; i<n; ++i) c.digit[i] = (code >> (2*i)) & 3;
        return;
    }
    for (int j=0; j<4; ++j) {
        int col = lists[v][j];
        if (used[col] & neighbours[bit(v)]) continue;
        used[col] |= bit(v);
        colour(v+1, code | (j << (2*v)), used);
        used[col] ^= bit(v);
    }
}

// Moving along one edge of the colour cube changes only one marginal.
// All acceptance checks are independent of the floating proposal.
bool verify(int rounds) {
    auto end = proper + size_of_support;
    for (int it=0; it<rounds; ++it) {
        for (int v=0; v<n; ++v) {
            double m[4] = {};
            for (auto c=proper; c!=end; ++c) m[c->digit[v]] += c->proposal;
            for (double &z : m) z = (total/4)/z;
            for (auto c=proper; c!=end; ++c) c->proposal *= m[c->digit[v]];
        }
    }
    Int sum = 0;
    for (auto c=proper; c!=end; ++c) {
        assert(c->proposal >= 0 && c->proposal <= total);
        sum += (mass[c->code] = llround(c->proposal));
    }
    mass[proper[0].code] += total-sum;
    for (int v=0; v<n; ++v) {
        Int m[4] = {}, best[4] = {};
        int pos[4] = {};
        for (auto c=proper; c!=end; ++c) {
            int j = c->digit[v], code = c->code;
            m[j] += mass[code];
            int other = code ^ (j << (2*v));
            Int w = min(mass[code],mass[other]);
            if (w > best[j]) best[j] = w, pos[j] = code;
        }
        for (int j=1; j<4; ++j) {
            Int delta = total/4-m[j];
            if (abs(delta)>best[j]) return false;
            if (delta) {
                mass[pos[j]] += delta;
                mass[pos[j] ^ (j << (2*v))] -= delta;
            }
        }
    }
    Int marg[n][4] = {};
    __int128 squares = 0;
    for (auto c=proper; c!=end; ++c) {
        Int w = mass[c->code];
        if (w<0 || w>total) return false;
        squares += __int128(w)*w;
        for (int i=0; i<n; ++i) marg[i][c->digit[i]] += w;
    }
    for (auto &row : marg) for (Int w : row) assert(w == total/4);
    return 384*squares <= __int128(total)*total;
}

void test(Masks cols) {
    sort(cols.begin(),cols.end());
    for (int a=1; a<4; ++a) {
        Masks other;
        for (int x : cols) other.push_back(image[a][x]);
        sort(other.begin(),other.end());
        if (other<cols) return;
    }
    ++count_by_size[cols.size()];
    if (cols.size()==4) return;
    int len[n] = {}, used[28] = {};
    for (int i=0; i<int(cols.size()); ++i)
        for (int v=0; v<n; ++v)
            if (cols[i]&bit(v)) lists[v][len[v]++] = i;
    for (int x : len) assert(x==4);
    size_of_support = 0;
    colour(0,0,used);
    assert(size_of_support>=384);
    bool ok = verify(5) || verify(15) || verify(80);
    if (!ok) {
        for (int x : cols) cerr << x << ' ';
        cerr << endl;
    }
    assert(ok);
    for (int i=0; i<size_of_support; ++i) mass[proper[i].code] = 0;
}

void enumerate(Masks &cols, array<int,n> remaining, const Masks &pool) {
    int i=0;
    while (i<n && remaining[i]==0) ++i;
    if (i==n) return test(cols);
    for (int m : pool) if (m&bit(i)) {
        auto next = remaining;
        int full = 0;
        for (int j=0; j<n; ++j) {
            if (m&bit(j)) --next[j];
            if (!next[j]) full |= bit(j);
        }
        Masks candidates;
        for (int u : pool) {
            if (u&full || ((u&bit(i)) && u<m)) continue;
            if (!(u&m) && (u&neighbours[m])) continue;
            candidates.push_back(u);
        }
        cols.push_back(m);
        enumerate(cols,next,candidates);
        cols.pop_back();
    }
}
} // namespace

int main() {
    Masks pool, cols;
    for (auto &e : edges) {
        neighbours[bit(e[0])] |= bit(e[1]);
        neighbours[bit(e[1])] |= bit(e[0]);
    }
    for (int m=1; m<128; ++m) {
        for (int i=0; i<n; ++i) if (m&bit(i)) {
            neighbours[m] |= neighbours[bit(i)];
            for (int a=0; a<4; ++a) {
                int j = i<2 ? i^(a&1) : i==2 ? i : 3+((i-3)^(a>>1));
                image[a][m] |= bit(j);
            }
        }
        int reached=m&-m;
        for (int i=0; i<n; ++i) reached |= neighbours[reached]&m;
        if (reached==m && (m&(m-1))) pool.push_back(m);
    }
    enumerate(cols,{4,4,4,4,4,4,4},pool);
    for (int i=4; i<=28; ++i) if (count_by_size[i])
        cout << i << " colours " << count_by_size[i] << endl;
}
