import SignalBoundary
import Lean
open Lean Elab Command Meta

def mainThms : List Name := [
  `SignalBoundary.steering,
  `SignalBoundary.duality,
  `SignalBoundary.exact_boundary,
  `SignalBoundary.max_signal_eq,
  `SignalBoundary.signal_of_nonlinear,
  `SignalBoundary.no_signalling_iff_born,
  `SignalBoundary.near_effect_of_weak_signal,
  `SignalBoundary.effect_constant_sharp,
  `SignalBoundary.evolution_silent_iff_born,
  `SignalBoundary.HadamardPair.device_signal_le,
  `SignalBoundary.HadamardPair.device_far,
  `SignalBoundary.no_dimension_free_bound,
  `SignalBoundary.multi_outcome_upper,
  `SignalBoundary.multi_outcome_lower,
  `SignalBoundary.aliceProb_physical,
  `SignalBoundary.exists_protocol,
  `SignalBoundary.HVModel.sum_flip_ge,
  `SignalBoundary.HVModel.nonequilibrium_signals,
  `SignalBoundary.HVModel.signal_le,
  `SignalBoundary.HVModel.immune_iff_local,
  `SignalBoundary.quantum_chsh,
  `SignalBoundary.quantum_nonequilibrium_signals,
  `SignalBoundary.toy_model,
  `SignalBoundary.HVModel.signal_le_measure,
  `SignalBoundary.HVModel.immune_all_iff,
  `SignalBoundary.HVModel.max_signal_curve,
  `SignalBoundary.threshold_optimal,
  `SignalBoundary.Packet.cdf_conserved,
  `SignalBoundary.Packet.outcome,
  `SignalBoundary.Packet.exists_guided,
  `SignalBoundary.impulsive_schrodinger,
  `SignalBoundary.impulsive_dens,
  `SignalBoundary.Packet.joint_wave,
  `SignalBoundary.joint_schrodinger,
  `SignalBoundary.Packet.run_outcome,
  `SignalBoundary.Packet.exists_run,
  `SignalBoundary.Packet.ae_run,
  `SignalBoundary.Packet.born_table,
  `SignalBoundary.bohm_born,
  `SignalBoundary.bohm_equilibrium_silent,
  `SignalBoundary.bohmBell_chsh,
  `SignalBoundary.bohmBell_up,
  `SignalBoundary.bohm_signal_curve,
  `SignalBoundary.bohmBell_other_silent,
  `SignalBoundary.bohm_trajectory_signal,
  `SignalBoundary.signal_le_of_near_isometry,
  `SignalBoundary.kerr_signal_le,
  `SignalBoundary.kerr_signal,
  `SignalBoundary.kerr_signal_pos,
  `SignalBoundary.reduced_device_silent,
  `SignalBoundary.collapse_model_silent,
  `SignalBoundary.dp_prob,
  `SignalBoundary.dp_silent,
  `SignalBoundary.silent_structure]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

/-- The only global instances of the project: two measures are probability measures. -/
def knownInstances : List Name := [`SignalBoundary.Packet.eq1_prob, `SignalBoundary.Packet.eq2_prob]

run_cmd do
  let env ← getEnv
  let mut tot : Nat := 0
  let mut allAx : NameSet := {}
  let mut bad : Array String := #[]
  let mut kinds : Array String := #[]
  for (m, i) in env.header.moduleNames.zipIdx do
    unless (`SignalBoundary).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      tot := tot + 1
      let ax ← liftCoreM (collectAxioms c)
      for a in ax do allAx := allAx.insert a
      if ci.isUnsafe then bad := bad.push s!"UNSAFE {c}"
      if ci.isPartial then bad := bad.push s!"PARTIAL {c}"
      if (Compiler.getImplementedBy? env c).isSome then bad := bad.push s!"IMPLEMENTED_BY {c}"
      if isExtern env c then bad := bad.push s!"EXTERN {c}"
      match ci with
      | .axiomInfo _ => bad := bad.push s!"AXIOM {c}"
      | .opaqueInfo _ => bad := bad.push s!"OPAQUE {c}"
      | .defnInfo _ => if !c.isInternalDetail then kinds := kinds.push s!"def  {c}"
      | .inductInfo _ => kinds := kinds.push s!"structure/inductive {c}"
      | _ => pure ()
      -- declarations written by hand have a source range; generated ones (`_sizeOf_inst`, `congr_simp`) do not
      if (← liftCoreM (findDeclarationRanges? c)).isSome then
        if !(`SignalBoundary).isPrefixOf (privateToUserName c) then bad := bad.push s!"OUTSIDE-NAMESPACE {c}"
        if (← liftTermElabM (isInstance c)) && !knownInstances.contains c then bad := bad.push s!"INSTANCE {c}"
  for a in allAx.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do bad := bad.push s!"AXIOM {a}"
  unless tot > 500 do throwError "only {tot} constants found: the project was not visited"
  logInfo m!"constants in project modules: {tot}\nunion of axioms over ALL of them: {allAx.toList}\nsuspicious: {bad}"
  logInfo m!"{"\n".intercalate kinds.toList}"
  unless bad.isEmpty do throwError "suspicious constants: {bad}"

/-- transitive project definitions occurring in a statement + the external constants they bottom out in -/
partial def stmtClosure (env : Environment) (todo : List Name) (seen : NameSet) (ext : NameSet) : NameSet × NameSet :=
  match todo with
  | [] => (seen, ext)
  | n :: r =>
    if seen.contains n || ext.contains n then stmtClosure env r seen ext
    else if (`SignalBoundary).isPrefixOf (modOf env n) then
      match env.find? n with
      | some ci =>
        let cs := ci.type.getUsedConstants.toList ++ (match ci with
          | .defnInfo d => d.value.getUsedConstants.toList
          | .inductInfo i => i.ctors
          | _ => [])
        stmtClosure env (cs ++ r) (seen.insert n) ext
      | none => stmtClosure env r seen ext
    else stmtClosure env r seen (ext.insert n)

run_cmd do
  let env ← getEnv
  let mut extAll : NameSet := {}
  for t in mainThms do
    let some ci := env.find? t | throwError "missing {t}"
    let ax ← liftCoreM (collectAxioms t)
    let (s, e) := stmtClosure env ci.type.getUsedConstants.toList {} {}
    for x in e.toList do extAll := extAll.insert x
    logInfo m!"{t}\n  isTheorem={ci matches .thmInfo _} axioms={ax}\n  project defs in statement: {s.toList.filter (!·.isInternalDetail)}"
  let mods := extAll.toList.map fun x => (x, modOf env x)
  logInfo m!"external roots (non-core): {mods.filter fun (_, m) => !((`Init).isPrefixOf m)}"

run_cmd do
  let env ← getEnv
  for t in mainThms do
    let some ci := env.find? t | continue
    let rows ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
      xs.mapM fun x => do
        let d ← x.fvarId!.getDecl
        let p ← isProp d.type
        pure m!"  [{if d.binderInfo.isInstImplicit then "inst" else if d.binderInfo.isImplicit then "impl" else "expl"}{if p then " PROP" else ""}] {d.userName} : {d.type}"
    logInfo m!"BINDERS {t}\n{MessageData.joinSep rows.toList "\n"}"
