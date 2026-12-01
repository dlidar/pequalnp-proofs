#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
U target;
vector<pair<int,int>> pairsToSeparate;
set<vector<U>> visited[12];
vector<U> solution;
U canon(U a){return min(a,~a);}
bool check(vector<U> wires,int k) {
 sort(wires.begin(),wires.end());int m=wires.size();
 if(binary_search(wires.begin(),wires.end(),canon(target)))return true;
 if(k==0||m>k+1||!visited[k].insert(wires).second)return false;
 for(auto [x,y]:pairsToSeparate){bool diff=false;for(U w:wires)if(((w>>x)^(w>>y))&1){diff=true;break;}if(!diff)return false;}
 for(int i=0;i<m;i++)for(int j=0;j<i;j++){
  U a=wires[i],b=wires[j];vector<U> base;
  for(int l=0;l<m;l++)if(l!=i&&l!=j)base.push_back(wires[l]);
  for(auto x:{a,~a})for(auto y:{b,~b}){
   U z=canon(x&y);if(z==0||binary_search(wires.begin(),wires.end(),z))continue;
   for(int mask=0;mask<4;mask++){auto v=base;v.push_back(z);if(mask&1)v.push_back(a);if(mask&2)v.push_back(b);if(v.size()<=size_t(k)&&check(v,k-1)){solution.push_back(z);return true;}}
  }
 }
 return false;
}

int main(int argc,char **argv) {
 if(argc<4)return 2;
 int n=stoi(argv[1]),k=stoi(argv[2]);
 target=stoull(argv[3]);
 // The five-input rows repeat across both halves of a 64-bit word.
 if(n==4) target=(target & 65535)*0x0001000100010001ull;
 if(n==5) target=(target & 0xffffffff)*0x0000000100000001ull;
 if(canon(target)==0) {cout<<"fits"<<endl;return 0;}
 vector<U> all(n,0);
 for(int r=0;r<64;r++)for(int j=0;j<n;j++)if(r>>j&1)all[j]|=U(1)<<r;
 for(int i=4;i<argc;i++){
   U w=stoull(argv[i]);
   w=n==4?(w&65535)*0x0001000100010001ull:(w&0xffffffff)*0x0000000100000001ull;
   all.push_back(w);
 }
 for(U &w:all)w=canon(w);
 sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());
 const int rows=1<<n;
 for(int gap=1;gap<=n;gap++)for(int x=0;x<rows;x++)for(int y=0;y<x;y++)
   if(__builtin_popcount(x^y)==gap&&(((target>>x)^(target>>y))&1))pairsToSeparate.emplace_back(x,y);
 for(unsigned mask=1;mask<(1u<<all.size());mask++) {
   vector<U> state;
   for(unsigned j=0;j<all.size();j++)if(mask>>j&1)state.push_back(all[j]);
   if(check(state,k)){cout<<"fits"<<endl;return 0;}
 }
 cout<<"excluded"<<endl;
}
