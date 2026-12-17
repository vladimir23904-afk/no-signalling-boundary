// Does the superluminal signal die out together with nonequilibrium?  Two entangled particles A (x) and B (y) in 1D boxes.
// They relax freely up to the waiting time tw.  Then B's side either does nothing or changes its own local Hamiltonian
// (H_B -> lam H_B).  Signal = total variation between the two distributions of A alone a time ds later (16 cells), and the
// largest shift of P(x_A < c) over c.  Quantum theory: both are zero.  Same points are used in both branches.
// Usage: signal_decay SEED NPOINTS eq|neq [LAM=3] [MODES=4] [TOL=1e-7]
// Output: tw, TV(joint distribution, |psi|^2) on 32x32 cells, TV signal of A, max shift of P(x_A<c), lost points.
include!("pilot.rs");
fn main(){let a:Vec<String>=std::env::args().collect();let(seed,np,eq)=(arg(&a,1,1u64),arg(&a,2,40000usize),a[3]=="eq");let lam=arg(&a,4,3f64);
 let mut r=R(seed);let w=W::new(&mut r,arg(&a,5,4),arg(&a,6,1e-7));let mut pts=w.sample(&mut r,np,eq);
 let steps=16;let dt=4.*PI/steps as f64;let mut bad=0;const B:usize=16;
 for k in 0..=steps{let t=k as f64*dt;let tv=htv(&cells(&pts,32),&w.eqcells(t,32)).1;
  let(p0,b0)=w.restart(t,1.).evolve(&pts,0.,dt);let(p1,b1)=w.restart(t,lam).evolve(&pts,0.,dt);
  let m=|p:&Vec<(f64,f64)>|{let mut v=vec![0.;B];for z in p{v[((z.0/PI*B as f64)as usize).min(B-1)]+=1./p.len() as f64;}v};
  let(u,v)=(m(&p0),m(&p1));let(mut s,mut c,mut d)=(0.,0f64,0f64);for i in 0..B{s+=(u[i]-v[i]).abs()/2.;c+=u[i]-v[i];d=d.max(c.abs());}
  println!("{:.5} {:.6} {:.6} {:.6} {}",t,tv,s,d,bad+b0+b1);bad+=b0;pts=p0;}}
