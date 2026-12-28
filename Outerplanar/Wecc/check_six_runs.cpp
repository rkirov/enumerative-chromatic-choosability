// Integer certificates for the one- and two-vertex runs in VertexRemovalSix.md.
// g++ -O3 -std=c++17 -fopenmp check_six_runs.cpp -o /tmp/check_six_runs
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using I = std::int64_t;
using Six = std::array<int,6>;
constexpr I precision = 1000000000;
constexpr int bins = 2048, unit = 1024, scale = 1000000;
constexpr I total = 1200000LL * unit;

// For 1 <= a/b <= 2, enclose precision * log(a/b) by rounding the
// first twelve terms of the atanh expansion in both directions.
struct Bounds { I lo, hi; };
Bounds base_log(I a, I b) {
    if (!(b <= a && a <= 2*b && b > 0)) std::abort();
    I z = precision*(a-b)/(a+b), lo = z, hi = z+1;
    I L = 0, H = 1; // the tail from exponent 25 costs less than one
    for (int i=1; i<=23; i+=2) {
        L += 2*lo/i;
        H += 2*hi/i+1;
        for (int j=0; j<2; ++j) {
            lo = lo*z/precision;
            hi = hi*(z+1)/precision+1;
        }
    }
    return {L,H};
}
Bounds log_ratio(I a, I b) {
    const auto two = base_log(2,1);
    int k = 0;
    while (a > 2*b) { b *= 2; ++k; }
    auto v = base_log(a,b);
    return {v.lo+k*two.lo,v.hi+k*two.hi};
}
int entropy[bins+1];
void init() {
    for (int i=1; i<=bins; ++i)
        entropy[i] = i*log_ratio(bins,i).lo*scale/(bins*precision);
}

// Colours 0..5 are hub labels, 6..11 are non-hub colours. -1 means absent.
struct Type {
    Six left, right, alpha, gamma;
    int holes;
};

// By interchanging sides we may take every left-only colour to be a hub colour.
// Hub labels come in classes common, left only, right only, outside.
// First sort alpha in each class, then number its non-hub images by first use.
// In gamma the remaining unused colours of each membership class are still
// interchangeable. Sorting gamma on equal alpha entries is also harmless.
template<class Visit>
void generate(Visit visit) {
    for (int p=0; p<=6; ++p) for (int h=0; h<=6-p; ++h)
    for (int r=0; r<=std::min(p,6-p-h); ++r) {
        Type t{};
        const int common=6-p-h, l=h+p, end=l+r;
        for (int i=0;i<6;++i) {
            t.left[i] = i<l ? i : 6+i-l;
            t.right[i] = i<h ? i : i<h+r ? i+p : 6+i-h-r;
        }
        auto same = [&](int i) { return i>0 && i!=h && i!=l && i!=end; };
        Six ac{},gc{};
        auto gamma = [&](auto self,int i,int used,int first,int priv,int holes)->void {
            if (i==6) { t.holes=holes; visit(t); return; }
            auto put = [&](int code,int col,int u,int f,int v) {
                if (same(i) && ac[i]==ac[i-1] && ac[i]!=2 && code<gc[i-1]) return;
                gc[i]=code; t.gamma[i]=col;
                self(self,i+1,u,f,v,holes+(col<0));
            };
            put(0,-1,used,first,priv);
            if (i<h || (l<=i && i<end)) put(1,i,used,first,priv);
            for (int j=0;j<first;++j) if (!(used&(1<<j)))
                put(2+j,6+j,used|(1<<j),first,priv);
            if (first<common) put(2+first,6+first,used|(1<<first),first+1,priv);
            if (priv<p-r) put(9,6+common+priv,used,first,priv+1);
        };
        auto alpha = [&](auto self,int i,int used,int holes)->void {
            if (i==6) { gamma(gamma,0,0,used,0,holes); return; }
            for (int code=same(i)?ac[i-1]:0;code<3;++code) {
                if ((code==1 && i>=l) || (code==2 && used>=common)) continue;
                ac[i]=code; t.alpha[i]=code==0 ? -1 : code==1 ? i : 6+used;
                self(self,i+1,used+(code==2),holes+(code==0));
            }
        };
        alpha(alpha,0,0,12-l-h-r);
    }
}

struct Row {
    int size, cells[36], mass;
    bool equal;
    std::uint64_t mask;
};
template<bool single> struct Problem {
    Row rows[150];
    int q[150][36];
    void setup(const Type& t) {
        int count=0;
        for(int b=0;b<6;++b) for(int a=0;a<6;++a) if(a!=b)
        for(int c=0;c<6;++c) if(c!=b) {
            Row &row=rows[count++];
            row.equal=a==c; row.size=0; row.mask=0;
            for(int x=0;x<6;++x) {
                int i=t.left[x];
                if(i==b || i==t.alpha[a] || (single && i==t.gamma[c])) continue;
                for(int y=0;y<6;++y) {
                    int j=t.right[y];
                    if(!single && (j==b || j==t.gamma[c] || i==j)) continue;
                    int z=6*x+y;
                    row.cells[row.size++]=z;
                    row.mask |= 1ULL<<z;
                }
            }
            if(row.size<12) std::abort();
        }
    }
    // Only the proposal uses floating point. Acceptance is decided by verify().
    void propose(int steps) {
        double w[12];
        std::fill(w,w+12,1.);
        for(int step=0;step<=steps;++step) {
            double cell[36], sums[36]={};
            for(int z=0;z<36;++z) cell[z]=w[z/6]*w[6+z%6];
            for(int i=0;i<150;++i) {
                auto &r=rows[i];
                double s=0;
                for(int l=0;l<r.size;++l) s+=cell[r.cells[l]];
                double m=r.mass/s;
                if(step<steps) {
                    for(int l=0;l<r.size;++l) {
                        int z=r.cells[l]; sums[z]+=cell[z]*m;
                    }
                } else {
                    I left=r.mass;
                    for(int l=1;l<r.size;++l) {
                        int z=r.cells[l]; double a=cell[z]*m;
                        if(!(a>=0 && a<=r.mass)) std::abort();
                        q[i][z]=int(a); left-=q[i][z];
                    }
                    if(left<0) std::abort();
                    q[i][r.cells[0]]=int(left);
                }
            }
            if(step<steps) {
                double col[12]={};
                for(int z=0;z<36;++z) {col[z/6]+=sums[z]; col[6+z%6]+=sums[z];}
                for(int j=0;j<12;++j) w[j]*=(total/6)/col[j];
            }
        }
    }
    // A move holds the row and the other coordinate fixed.
    bool repair(int stride) {
        I delta[6]={};
        for(int i=0;i<150;++i) {
            auto &r=rows[i];
            for(int l=0;l<r.size;++l) {
                int z=r.cells[l]; delta[z/stride%6]+=q[i][z];
            }
        }
        for(auto &v:delta) v-=total/6;
        for(int x=0;x<6;++x) if(delta[x]>0)
        for(int y=0;y<6 && delta[x]>0;++y) if(delta[y]<0) {
            for(int i=0;i<150 && delta[x]>0 && delta[y]<0;++i) {
                for(int j=0;j<6;++j) {
                    int z=x*stride+j*(6/stride), w=y*stride+j*(6/stride);
                    if((rows[i].mask>>z&1) && (rows[i].mask>>w&1)) {
                        int d=std::min<I>(q[i][z],std::min(delta[x],-delta[y]));
                        q[i][z]-=d; q[i][w]+=d;
                        delta[x]-=d; delta[y]+=d;
                        if(!delta[x] || !delta[y]) break;
                    }
                }
            }
        }
        for(auto v:delta) if(v) return false;
        return true;
    }
    // Interpolate lower bounds for -p log p between consecutive grid points.
    I verify(int pi) const {
        I col[12]={}, h=0;
        for(int i=0;i<150;++i) {
            const auto &r=rows[i];
            int m=(r.equal?4*pi:10000-pi)*unit;
            I sum=0;
            for(int l=0;l<r.size;++l) {
                int z=r.cells[l], v=q[i][z];
                if(v<0 || v>m) std::abort();
                sum+=v; col[z/6]+=v; col[6+z%6]+=v;
                if(v==m) continue;
                I b=I(v)*bins/m, left=I(v)*bins-b*m;
                h+=(m-left)*entropy[b]+left*entropy[b+1];
            }
            if(sum!=m) std::abort();
        }
        for(auto v:col) if(v!=total/6) std::abort();
        static const I d=log_ratio(single?24:12,1).hi/1000+1, e=log_ratio(single?18:13,1).hi/1000+1;
        return h-total/10000*(pi*d+(10000-pi)*e);
    }
    int check(Type t) {
        if constexpr(single) {
            // A spare independent uniform second coordinate adds log(6) to both sides.
            int hub=0, a=0, c=0;
            for(int i=0;i<6;++i) {
                hub+=t.left[i]>=6; a+=t.alpha[i]<0; c+=t.gamma[i]<0;
            }
            t.holes=hub+std::max(a,c);
        }
        if(!t.holes) return scale; // uniform ordinary colouring, by symmetry
        setup(t);
        int low=scale;
        for(int pi:{single?2352:1397,single?2950:2353}) {
            for(auto &r:rows) r.mass=(r.equal?4*pi:10000-pi)*unit;
            bool ok=false;
            for(int steps:{3,8,20,50}) {
                propose(steps);
                if(!repair(6) || !repair(1)) continue;
                I g=verify(pi);
                if(g>=total*t.holes*25000) {
                    low=std::min(low,int(g/(total*t.holes)));
                    ok=true; break;
                }
            }
            if(!ok) return -1;
        }
        return low;
    }
};
template<bool single> int run() {
    std::vector<Type> types;
    generate([&](const Type& t){if(!single || t.left==t.right) types.push_back(t);});
    const std::size_t expected = single ? 103396 : 1449047;
    if(types.size()!=expected) std::abort();
    std::cout<<(single?"One":"Two")<<"-vertex cases including constant: "
             <<types.size()<<std::endl;
    int low=scale, failed=0;
    #pragma omp parallel for schedule(dynamic,100) reduction(min:low) reduction(+:failed)
    for(int i=0;i<int(types.size());++i) {
        Problem<single> p;
        int result=p.check(types[i]);
        if(result<0) ++failed;
        else low=std::min(low,result);
    }
    std::cout<<"Failures: "<<failed<<", minimum certified millionths per hole: "<<low<<std::endl;
    return failed!=0;
}
int main() {
    init();
    return run<true>() || run<false>();
}
