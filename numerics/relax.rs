// De Broglie-Bohm relaxation in a 2D box (Valentini-Westman set-up); physics in pilot.rs.
// Usage: relax SEED NPOINTS eq|neq [MODES=4] [TOL=1e-7]     (MODES^2 modes; rho_0 = |phi_11|^2, or |psi_0|^2 for `eq`)
// Output: t, H, TV on 32x32 cells, lost points, then H, TV on 16x16 and on 64x64 cells.
include!("pilot.rs");
fn main(){let a:Vec<String>=std::env::args().collect();let(seed,np,eq)=(arg(&a,1,1u64),arg(&a,2,40000usize),a[3]=="eq");
 let mut r=R(seed);let w=W::new(&mut r,arg(&a,4,4),arg(&a,5,1e-7));let mut pts=w.sample(&mut r,np,eq);
 let steps=16;let dt=4.*PI/steps as f64;let mut bad=0;
 for k in 0..=steps{let t=k as f64*dt;let o:Vec<_>=[32,16,64].iter().map(|&c|htv(&cells(&pts,c),&w.eqcells(t,c))).collect();
  println!("{:.5} {:.6} {:.6} {} {:.6} {:.6} {:.6} {:.6}",t,o[0].0,o[0].1,bad,o[1].0,o[1].1,o[2].0,o[2].1);
  if k<steps{let(p,b)=w.evolve(&pts,t,t+dt);pts=p;bad+=b;}}}
