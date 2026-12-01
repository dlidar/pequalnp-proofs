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
int main(int argc, char **argv) {
 if (argc != 4) return 2;
 goal = norm(stoul(argv[1]));
 if (goal == 0) { cout << "fits" << endl; return 0; }
 W cache = norm(stoul(argv[2]));
 int budget = stoi(argv[3]);
 array<W,6> inputs{};
 for(int r=0;r<32;r++) for(int i=0;i<5;i++) if(r>>i&1) inputs[i]|=W(1)<<r;
 inputs[5]=cache;
 for(int subset=1;subset<64;subset++) {
  State initial{}; int n=0;
  for(int i=0;i<6;i++) if(subset>>i&1) initial[n++]=inputs[i];
  if(go(initial,n,budget)) { cout<<"fits"<<endl; return 0; }
 }
 cout<<"excluded"<<endl;
}
