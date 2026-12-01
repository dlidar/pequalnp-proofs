#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
using namespace std;
using W=uint64_t;
using State=array<W,10>;
struct H {size_t operator()(const State&s)const {size_t z=1;for(W a:s)z=(z^a)*0x9e3779b97f4a7c15ull;return z;}};
unordered_set<State,H> seen[10];
W goal;
W norm(W v){return (v&1)?~v:v;}
bool separates(const State&s,int n){
 for(W p=goal;p;p&=p-1){int i=__builtin_ctzll(p);W bad=~goal;for(int j=0;j<n&&bad;j++)bad&=s[j]>>i&1?s[j]:~s[j];if(bad)return false;}return true;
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
 if(argc!=3){cerr<<"expected a truth-table mask and a gate budget from 0 through 9"<<endl;return 2;}
 int budget=stoi(argv[2]);
 if(budget<0||budget>=10){cerr<<"supported gate budgets are 0 through 9"<<endl;return 2;}
 goal=stoull(argv[1]);State s{};for(int r=0;r<64;r++)for(int i=0;i<6;i++)if(r>>i&1)s[i]|=W(1)<<r;bool res=go(s,6,budget);cout<<(res?"fits":"excluded")<<" "<<goal<<" ";for(auto const&t:seen)cout<<t.size()<<" ";cout<<endl;}
