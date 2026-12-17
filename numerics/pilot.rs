// Common core: de Broglie-Bohm dynamics in the box [0,pi]^2, hbar = m = 1.
// psi = (1/md) sum_{m,n=1..md} e^{i th_mn} (2/pi) sin(mx) sin(ny) e^{-i(m^2 + lam n^2)t/2},  velocity (Im psi_x/psi, lam Im psi_y/psi).
// lam = 1 is the Valentini-Westman set-up; lam != 1 is a change of the local Hamiltonian of the second particle only.
use std::f64::consts::PI; use std::thread;
const MM:usize=8;
struct R(u64);
impl R{fn f(&mut self)->f64{self.0=self.0.wrapping_add(0x9E3779B97F4A7C15);let mut z=self.0;z=(z^(z>>30)).wrapping_mul(0xBF58476D1CE4E5B9);z=(z^(z>>27)).wrapping_mul(0x94D049BB133111EB);((z^(z>>31))>>11) as f64/(1u64<<53) as f64}}
type P=[[f64;MM];MM];
#[derive(Clone,Copy)] struct W{th:P,md:usize,lam:f64,tol:f64}
impl W{
 fn new(r:&mut R,md:usize,tol:f64)->W{let mut th=[[0.;MM];MM];for m in 0..md{for n in 0..md{th[m][n]=2.*PI*r.f();}} W{th,md,lam:1.,tol}}
 fn en(&self,m:usize,n:usize)->f64{(((m+1)*(m+1)) as f64+self.lam*((n+1)*(n+1)) as f64)/2.}
 // same state at time t, restarted at time 0 with another lam
 fn restart(&self,t:f64,lam:f64)->W{let mut w=*self;for m in 0..self.md{for n in 0..self.md{w.th[m][n]-=self.en(m,n)*t;}}w.lam=lam;w}
 fn coef(&self,t:f64)->(P,P){let mut a=[[0.;MM];MM];let mut b=a;for m in 0..self.md{for n in 0..self.md{let p=self.th[m][n]-self.en(m,n)*t;a[m][n]=p.cos();b[m][n]=p.sin();}}(a,b)}
 fn psi(&self,c:&(P,P),x:f64,y:f64)->[f64;6]{
  let mut sx=[0.;MM];let mut cx=sx;let mut sy=sx;let mut cy=sx;
  for m in 0..self.md{let k=(m+1) as f64;let(s,c)=(k*x).sin_cos();sx[m]=s;cx[m]=k*c;let(s,c)=(k*y).sin_cos();sy[m]=s;cy[m]=k*c;}
  let mut o=[0.;6];
  for m in 0..self.md{for n in 0..self.md{let(a,b)=(c.0[m][n],c.1[m][n]);let p=sx[m]*sy[n];let q=cx[m]*sy[n];let r=sx[m]*cy[n];
   o[0]+=a*p;o[1]+=b*p;o[2]+=a*q;o[3]+=b*q;o[4]+=a*r;o[5]+=b*r;}} o}
 fn vel(&self,t:f64,x:f64,y:f64)->(f64,f64){let o=self.psi(&self.coef(t),x,y);let d=(o[0]*o[0]+o[1]*o[1]).max(1e-300);((o[3]*o[0]-o[2]*o[1])/d,self.lam*(o[5]*o[0]-o[4]*o[1])/d)}
 fn rk4(&self,t:f64,h:f64,x:f64,y:f64)->(f64,f64){let a=self.vel(t,x,y);let b=self.vel(t+h/2.,x+h/2.*a.0,y+h/2.*a.1);let c=self.vel(t+h/2.,x+h/2.*b.0,y+h/2.*b.1);let d=self.vel(t+h,x+h*c.0,y+h*c.1);(x+h/6.*(a.0+2.*b.0+2.*c.0+d.0),y+h/6.*(a.1+2.*b.1+2.*c.1+d.1))}
 fn adv(&self,mut t:f64,t1:f64,mut x:f64,mut y:f64)->(f64,f64,bool){let mut h=0.01f64;let tol=self.tol;let mut n=0;
  while t<t1-1e-13{ if t+h>t1{h=t1-t;} let a=self.rk4(t,h,x,y);let b=self.rk4(t,h/2.,x,y);let b=self.rk4(t+h/2.,h/2.,b.0,b.1);
   let e=((a.0-b.0).powi(2)+(a.1-b.1).powi(2)).sqrt()/15.; n+=1;
   if e<tol*h.max(1e-6)||h<1e-9{t+=h;x=b.0+(b.0-a.0)/15.;y=b.1+(b.1-a.1)/15.;}
   h*=(0.9*(tol*h.max(1e-6)/(e+1e-300)).powf(0.25)).clamp(0.2,2.5); if n>2_000_000{return(x,y,false);} }
  (x,y,x>=0.&&x<=PI&&y>=0.&&y<=PI)}
 // |psi|^2 integrated over c x c cells
 fn eqcells(&self,t:f64,c:usize)->Vec<f64>{let s=256/c;let k=self.coef(t);let mut v=vec![0.;c*c];let h=PI/256.;for i in 0..256{for j in 0..256{let o=self.psi(&k,(i as f64+0.5)*h,(j as f64+0.5)*h);v[i/s*c+j/s]+=(o[0]*o[0]+o[1]*o[1])*h*h*4./PI/PI/(self.md*self.md) as f64;}}v}
 // np points from |psi_0|^2 (eq) or from the ground state |phi_11|^2
 fn sample(&self,r:&mut R,np:usize,eq:bool)->Vec<(f64,f64)>{let c0=self.coef(0.);let mut pts=vec![];let bound=if eq{self.md.pow(4) as f64}else{1.};
  while pts.len()<np{let(x,y,u)=(PI*r.f(),PI*r.f(),r.f()*bound);let d=if eq{let o=self.psi(&c0,x,y);o[0]*o[0]+o[1]*o[1]}else{(x.sin()*y.sin()).powi(2)};if u<d{pts.push((x,y));}}pts}
 fn evolve(&self,pts:&Vec<(f64,f64)>,t:f64,t1:f64)->(Vec<(f64,f64)>,usize){let nt=8;let ch=(pts.len()+nt-1)/nt;let w=*self;
  let hs:Vec<_>=pts.chunks(ch).map(|c|{let c=c.to_vec();thread::spawn(move||{let mut b=0;let v:Vec<_>=c.iter().map(|p|{let z=w.adv(t,t1,p.0,p.1);if !z.2{b+=1;}(z.0.clamp(0.,PI),z.1.clamp(0.,PI))}).collect();(v,b)})}).collect();
  let mut o=vec![];let mut bad=0;for h in hs{let(v,b)=h.join().unwrap();o.extend(v);bad+=b;}(o,bad)}
}
fn cells(pts:&Vec<(f64,f64)>,c:usize)->Vec<f64>{let mut v=vec![0.;c*c];for p in pts{let i=((p.0/PI*c as f64)as usize).min(c-1);let j=((p.1/PI*c as f64)as usize).min(c-1);v[i*c+j]+=1./pts.len() as f64;}v}
fn htv(v:&Vec<f64>,q:&Vec<f64>)->(f64,f64){let(mut hh,mut tv)=(0.,0.);for i in 0..v.len(){if v[i]>0.{hh+=v[i]*(v[i]/q[i]).ln();}tv+=(v[i]-q[i]).abs()/2.;}(hh,tv)}
fn arg<T:std::str::FromStr>(a:&Vec<String>,i:usize,d:T)->T{a.get(i).and_then(|s|s.parse().ok()).unwrap_or(d)}
