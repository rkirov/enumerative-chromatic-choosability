// Check the three seven-row path bounds. Standard C++17, no external data.
#include <algorithm>
#include <iostream>
#include <cstdlib>

int I[7][7], w[6]={1242,1188,1207,1207,1188,1242};
long long leaves=0;
int low[3]={100000,100000,100000};
int goal[3];
void visit(int a, int d) {
    if (d==7) {
        int dp[8]={0,0,0,0,0,0,0,1};
        for (int i=6;i>=0;--i) for(int j=i;j<7;++j)
            dp[i]+=((j-i)%2?-1:1)*I[i][j]*dp[j+1];
        ++leaves;
        for(int i=0;i<3;++i) low[i]=std::min(low[i],dp[0]-goal[i]);
        return;
    }
    int b=a+d, l=std::max(0,I[a][b-1]+I[a+1][b]-I[a+1][b-1]);
    int u=std::min(I[a][b-1],I[a+1][b]);
    for(int v=l;v<=u;++v) {
        I[a][b]=v;
        if(b==6) visit(0,d+1); else visit(a+1,d);
    }
}
int main() {
    for(int i=0;i<7;++i) I[i][i]=5;
    for(int code=0;code<46656;++code) {
        int x=code,s=0,t=0,r=0;
        for(int i=0;i<6;++i) {
            int d=4-(I[i][i+1]=x%6);
            x/=6; s+=d; t+=w[i]*d; r+=std::abs(d);
        }
        goal[0]=26624+1100*s;
        goal[1]=r<=3?26786+1230*s:0;
        goal[2]=r<=2?26915+t:0;
        visit(0,2);
    }
    std::cout<<"interval profiles "<<leaves<<", min slacks";
    for(int x:low) std::cout<<" "<<x;
    std::cout<<std::endl;
    return *std::min_element(low,low+3)<0;
}
