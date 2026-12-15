// Exclude n! + 1 = square for all 0 <= n < 2^27 except n=4,5,7.
// g++ -O3 -std=c++17 finite.cpp -o finite && ./finite
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u64=std::uint64_t;
constexpr u64 L=1ull<<27;
std::vector<std::uint8_t> live(L,1);
u64 last=L;
bool done=false;
template<u64 p> void step(){
  if(done)return;
  if(p<=last || p>=(1ull<<28))std::abort();
  for(u64 j=2;j*j<=p;++j)if(p%j==0)std::abort();
  last=p;
  u64 f=1,count=0;
  for(u64 n=0;n<L; ++n){
    if(n)f=(f*n)%p;
    if(!live[n])continue;
    u64 a=(f+1)%p,r=1;
    for(u64 e=(p-1)/2;e;e>>=1,a=(a*a)%p)if(e&1)r=(r*a)%p;
    // A nonzero square has r = 1 by Fermat. Always keep zero.
    if(r!=0 && r!=1)live[n]=0;else ++count;
  }
  std::printf("p=%llu  survivors=%llu\n",(unsigned long long)p,(unsigned long long)count);
  std::fflush(stdout);
  done=(count==3 && live[4] && live[5] && live[7]);
}
int main(){
  step<134217757>();
  step<134217773>();
  step<134217779>();
  step<134217781>();
  step<134217799>();
  step<134217803>();
  step<134217823>();
  step<134217827>();
  step<134217869>();
  step<134217877>();
  step<134217893>();
  step<134217917>();
  step<134217929>();
  step<134217931>();
  step<134217943>();
  step<134217973>();
  step<134217977>();
  step<134217989>();
  step<134218031>();
  step<134218037>();
  step<134218039>();
  step<134218057>();
  step<134218069>();
  step<134218081>();
  step<134218103>();
  step<134218153>();
  step<134218159>();
  step<134218169>();
  step<134218171>();
  step<134218181>();
  step<134218199>();
  step<134218237>();
  step<134218243>();
  step<134218289>();
  step<134218291>();
  step<134218303>();
  step<134218307>();
  step<134218327>();
  step<134218391>();
  step<134218397>();
  step<134218421>();
  step<134218423>();
  step<134218429>();
  step<134218433>();
  step<134218459>();
  step<134218463>();
  step<134218481>();
  step<134218493>();
  if(!done) return 1;
  for(u64 n=0;n<L;++n)if(live[n]){
    u64 f=1;
    for(u64 a=2;a<=n;++a)f*=a;
    u64 m=(n==4?5:n==5?11:71);
    if(f+1!=m*m)return 2;
    std::printf("n=%llu  m=%llu\n",(unsigned long long)n,(unsigned long long)m);
  }
  std::puts("PASS: complete interval 0 <= n < 134217728");
}

