// Exact live-wire search with AND/OR/NOT, on the complete eight-input truth table.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using W=std::array<uint64_t,4>;
using S=std::vector<W>;
W goal; unsigned long long count[16]={};
W neg(W a){for(auto& z:a)z=~z;return a;}
W gate(W a,W b,bool op){for(int i=0;i<4;i++)a[i]=op?(a[i]|b[i]):(a[i]&b[i]);return a;}
bool sep(const S&s,bool allow){
 for(int h=0;h<4;h++)for(uint64_t n=~goal[h];n;n&=n-1){
  int i=__builtin_ctzll(n); W unseen=goal;
  for(const auto &a:s){bool v=a[h]>>i&1;
   if(v&&!allow)continue;
   for(int k=0;k<4;k++)unseen[k]&=(v?a[k]:~a[k]);
   if(!(unseen[0]|unseen[1]|unseen[2]|unseen[3]))break;
  }
  if(unseen[0]|unseen[1]|unseen[2]|unseen[3])return false;
 }
 return true;
}
bool dfs(const S&s,int k,int t){
 if(s.size()==1 && s[0]==goal && !t)return true;
 int slack=k+1-int(s.size())-t;
 if(!k||slack<0||!sep(s,t>0))return false;
 ++count[k];int L=(int)s.size();
 auto extend=[&](W v,int a,int b,int nt){
   if(v==W{}||neg(v)==W{}||std::find(s.begin(),s.end(),v)!=s.end())return false;
   for(int keep=0;keep<(b<0?2:4);keep++){
    if(__builtin_popcount(unsigned(keep))>slack)continue;
    S next;next.reserve(s.size()+1);
    for(int j=0;j<L;j++)if((j!=a||(keep&1))&&(j!=b||(keep&2)))next.push_back(s[j]);next.push_back(v);
    if(dfs(next,k-1,nt))return true;
   }
   return false;
 };
 for(int i=0;i<L;i++){
  if(t&&extend(neg(s[i]),i,-1,t-1))return true;
  for(int j=i+1;j<L;j++)for(bool op:{false,true})if(extend(gate(s[i],s[j],op),i,j,t))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 S raw(8);int k=atoi(argv[1]),t=atoi(argv[2]);
 for(unsigned r=0;r<256;r++){
  for(int i=0;i<8;i++)if((r>>i)&1)raw[i][r>>6]|=uint64_t(1)<<(r%64);
  bool a=(r&3)!=0,b=(r&48)!=0,x=r&64,y=r&128,c=r&4,d=r&8;
  if(int(a)+int(b)+int(x)+int(y)>=2 || (x&&c)||(y&&d))goal[r>>6]|=uint64_t(1)<<(r%64);
 }
 // Every raw input is essential. Removing one must fail even with free complements.
 for(int i=0;i<8;i++){auto u=raw;u.erase(u.begin()+i);if(sep(u,true))return 3;}
 bool w=dfs(raw,k,t);
 std::cout<<"budget "<<k<<" NOTs "<<t<<" witness "<<w<<"\n";
 for(int i=1;i<=k;i++)std::cout<<i<<" "<<count[i]<<"\n";
}
