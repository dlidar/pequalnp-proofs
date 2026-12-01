#include <vector>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
using namespace std;
using W=uint32_t;
using State=array<W,10>;
struct H {size_t operator()(const State&s)const {size_t z=1;for(W a:s)z=(z^a)*0x9e3779b97f4a7c15ull;return z;}};
unordered_set<State,H> seen[10];
W goal;
W norm(W v){return (v&1)?~v:v;}
bool separates(const State&s,int n){
 for(W p=goal;p;p&=p-1){int i=__builtin_ctz(p);W bad=~goal;for(int j=0;j<n&&bad;j++)bad&=s[j]>>i&1?s[j]:~s[j];if(bad)return false;}return true;
}
bool go(State s,int n,int k){
 if(n==1&&s[0]==goal)return true;
 if(!k||n>k+1||!separates(s,n))return false;
 sort(s.begin(),s.begin()+n);
 if(!seen[k].insert(s).second)return false;
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
 W x=s[a],y=s[b];
 for(W v:{norm(x&y),norm(x|y),norm(x&~y),norm(~x&y)}){
 if(!v||binary_search(s.begin(),s.begin()+n,v))continue;
 for(int f=0;f<4;f++){
  int m=n-1+__builtin_popcount((unsigned)f);if(m>k)continue;
  State h{};int z=0;for(int i=0;i<n;i++)if((i!=a||(f&1))&&(i!=b||(f&2)))h[z++]=s[i];
  h[z]=v;if(go(h,m,k-1))return true;
 }
 }}
 return false;
}

int main(int argc,char**argv){
 if(argc<3)return 2;
 goal=norm(stoul(argv[1]));int k=stoi(argv[2]);
 if(goal==0){cout<<"fits"<<endl;return 0;}
 vector<W> all;
 for(int a=3;a<argc;a++)all.push_back(norm(stoul(argv[a])));
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());
 all.erase(remove(all.begin(),all.end(),0),all.end());
 for(unsigned mask=1;mask<(1u<<all.size());mask++){
  State s{};int n=0;
  for(unsigned j=0;j<all.size();j++)if(mask>>j&1)s[n++]=all[j];
  if(go(s,n,k)){cout<<"fits"<<endl;return 0;}
 }
 cout<<"excluded"<<endl;
}
