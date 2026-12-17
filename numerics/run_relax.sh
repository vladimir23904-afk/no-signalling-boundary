#!/bin/bash
# Reproduces everything in data/relax/ (about 2 hours on 8 threads).  Usage: run_relax.sh DIR_FOR_BINARIES [OUT_DIR]
set -e; cd "$(dirname "$0")"; B="$1"; O="${2:-data/relax}"; mkdir -p "$B" "$O"
rustc -O -C target-cpu=native -o "$B/relax.exe" relax.rs; rustc -O -C target-cpu=native -o "$B/signal.exe" signal_decay.rs
r(){ f="$O/$1.txt"; shift; [ -s "$f" ] || { "$@" > "$f.part"; mv "$f.part" "$f"; echo "$f"; }; }
for s in 1 2 3 4 5 6 7 8; do r neq_s$s "$B/relax.exe" $s 40000 neq; done          # main set
for s in 1 2 3 4 5 6; do r eq_s$s "$B/relax.exe" $s 20000 eq; done                # control: start from |psi|^2
for s in 1 2 3 4 5 6; do r sig_neq_s$s "$B/signal.exe" $s 20000 neq; done         # decay of the signal
for s in 1 2; do r sig_eq_s$s "$B/signal.exe" $s 20000 eq; done                   # control: no signal in equilibrium
r neq_s1_tol1e-5 "$B/relax.exe" 1 40000 neq 4 1e-5                                # integrator tolerance
r neq_s1_tol1e-9 "$B/relax.exe" 1 40000 neq 4 1e-9
r neq_s1_n10000 "$B/relax.exe" 1 10000 neq                                        # number of particles
r neq_s1_n160000 "$B/relax.exe" 1 160000 neq
for m in 2 3 5 6; do for s in 1 2 3 4; do r neq_m${m}_s$s "$B/relax.exe" $s 20000 neq $m; done; done   # number of modes m^2
echo done
