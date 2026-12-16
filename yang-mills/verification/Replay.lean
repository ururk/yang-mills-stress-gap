import Lean
import Lean.Replay

/-! A second kernel check of the local declarations. Only the pinned upstream
definitions and Mathlib are imported into the base environment. Invoke this
script with the local module names from a successful clean build. -/
open Lean

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[
    { module := `Mathlib },
    { module := `YangMills.Existence },
    { module := `OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1 },
    { module := `OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2 }]
  let env ← importModules imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let file ← findOLean mod.toName
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing module {mod}")
    for name in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Unexpected local axiom {name}")
      -- Lean emits auxiliary compiler implementations for recursive definitions.
      -- The checked logical definitions remain in the replay set.
      if (ci.isUnsafe || ci.isPartial) && name == `StressGap.prefixMap._unsafe_rec then
        IO.println s!"Skipping compiler implementation {name}"
        continue
      if ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Uncheckable local declaration {name}")
      decls := decls.insert name ci
  unless decls.contains `WilsonPair.target_of_one_decay && decls.contains `WilsonPair.phase_gap &&
      decls.contains `PhaseChoice.train_iff_gap && decls.contains `PhaseChoice.target_of_one_test &&
      decls.contains `PhaseChoice.Ratio.signs_iff_gap &&
      decls.contains `PhaseChoice.Ratio.target_of_one_sign_test &&
      decls.contains `PhaseChoice.Ratio.limited_iff_common &&
      decls.contains `WilsonCut.reflection_positive && decls.contains `WilsonCut.uniform_orders &&
      decls.contains `WilsonCut.Obstruction.no_fraction && decls.contains `WilsonCut.target_of_prediction &&
      decls.contains `Thermal.kernel_bound && decls.contains `WilsonStrip.represents &&
      decls.contains `WilsonStrip.defect_nonneg && decls.contains `WilsonStrip.rate &&
      decls.contains `WilsonStrip.target_of_defect &&
      decls.contains `Rect.partition_eq && decls.contains `Rect.pressure_law &&
      decls.contains `Pressure.measured_double && decls.contains `Pressure.finite_seed &&
      decls.contains `Pressure.compare_seed && decls.contains `WilsonStrip.box_ratio &&
      decls.contains `WilsonStrip.estimate && decls.contains `WilsonStrip.target_of_seed &&
      decls.contains `Physical.finite_rate && decls.contains `Physical.target_of_window &&
      decls.contains `Physical.no_early_test && decls.contains `Physical.critical_above &&
      decls.contains `Signs.flat_count && decls.contains `Signs.cost &&
      decls.contains `Signs.factor && decls.contains `Signs.fits &&
      decls.contains `Signs.no_bounded_test && decls.contains `Signs.transfer_test &&
      decls.contains `Signs.moment && decls.contains `Signs.transfer &&
      decls.contains `Flow.derivative && decls.contains `Flow.advance &&
      decls.contains `Flow.calendar && decls.contains `Flow.profile &&
      decls.contains `Flow.energy_witnesses && decls.contains `Flow.target_of_energy &&
      decls.contains `Seam.overlap && decls.contains `Seam.covariance &&
      decls.contains `Seam.effective && decls.contains `Seam.varying_partition &&
      decls.contains `Seam.physical && decls.contains `Seam.expand &&
      decls.contains `Seam.small_test && decls.contains `Seam.short_scale &&
      decls.contains `Seam.target_of_plaquettes &&
      decls.contains `Mirror.rect_rp && decls.contains `Mirror.shift_rp &&
      decls.contains `Mirror.unitVec_deriv && decls.contains `Mirror.path_bound &&
      decls.contains `Mirror.speed && decls.contains `Mirror.pressure_bound &&
      decls.contains `Mirror.test && decls.contains `Mirror.wide &&
      decls.contains `Mirror.short_scale && decls.contains `Mirror.target_of_matched &&
      decls.contains `Mirror.trace_bound && decls.contains `Mirror.tilt_bound &&
      decls.contains `Mirror.integrated && decls.contains `Mirror.w_mul &&
      decls.contains `Mirror.small_move && decls.contains `Mirror.move_upper &&
      decls.contains `Mirror.move_lower && decls.contains `Mirror.perturbed &&
      decls.contains `Mirror.entropy && decls.contains `Mirror.log_floor &&
      decls.contains `Mirror.bulk && decls.contains `Mirror.running_obstruction &&
      decls.contains `Slice.sandwich && decls.contains `Slice.identity &&
      decls.contains `Slice.info_physical && decls.contains `Slice.info_test &&
      decls.contains `Slice.short_scale && decls.contains `Slice.target_of_affinity &&
      decls.contains `Slice.chain && decls.contains `Slice.log_odds &&
      decls.contains `Slice.pin_physical && decls.contains `Slice.attained &&
      decls.contains `Slice.sum_square && decls.contains `Slice.target_of_budget &&
      decls.contains `Slice.short_links && decls.contains `Slice.target_of_local &&
      decls.contains `Slice.scale && decls.contains `Slice.rate_obstruction &&
      decls.contains `Slice.fourth_power && decls.contains `Slice.target_of_power &&
      decls.contains `Slice.average_compare && decls.contains `Slice.average_bound &&
      decls.contains `Slice.mean_bound && decls.contains `Slice.weight_eq &&
      decls.contains `Slice.mean_info && decls.contains `Slice.target_of_mean &&
      decls.contains `Orbit.energy && decls.contains `Orbit.pin_move &&
      decls.contains `Orbit.tree && decls.contains `Orbit.fix_law &&
      decls.contains `Orbit.trim_information && decls.contains `Orbit.target_of_loops &&
      decls.contains `Orbit.power_ball && decls.contains `Orbit.rate &&
      decls.contains `Orbit.late_density && decls.contains `Orbit.low_fix &&
      decls.contains `Orbit.restrict_fix && decls.contains `Orbit.negligible &&
      decls.contains `Orbit.asymptotic && decls.contains `Orbit.window_iff &&
      decls.contains `Orbit.low_iff && decls.contains `Orbit.too_short &&
      decls.contains `Orbit.target_of_low && decls.contains `Orbit.target_of_sublevel &&
      decls.contains `Orbit.cooling && decls.contains `Orbit.flat_cost &&
      decls.contains `Orbit.above_band && decls.contains `Orbit.below_band &&
      decls.contains `Orbit.shell_mass && decls.contains `Orbit.shell_log &&
      decls.contains `Orbit.running_core && decls.contains `Orbit.core_iff &&
      decls.contains `Orbit.target_of_shell &&
      decls.contains `Balance.trial && decls.contains `Balance.pack &&
      decls.contains `Balance.budget && decls.contains `Balance.surface &&
      decls.contains `Balance.thermo && decls.contains `Balance.rate &&
      decls.contains `Balance.shell_surface && decls.contains `Balance.uniform &&
      decls.contains `Balance.upper && decls.contains `Balance.decay &&
      decls.contains `Balance.fixed_iff && decls.contains `Balance.window_iff &&
      decls.contains `Balance.separation && decls.contains `Balance.target_of_fixed &&
      decls.contains `Cluster.moment && decls.contains `Cluster.trace &&
      decls.contains `Cluster.axis && decls.contains `Cluster.slope &&
      decls.contains `Cluster.at_end && decls.contains `Cluster.pressure_law &&
      decls.contains `Cluster.finite && decls.contains `Cluster.exponential &&
      decls.contains `Cluster.direct && decls.contains `Cluster.sign &&
      decls.contains `Cluster.gram_label && decls.contains `Cluster.purity_labels &&
      decls.contains `Cluster.rank_norm && decls.contains `Cluster.short_start &&
      decls.contains `Cluster.read_floor && decls.contains `Cluster.target &&
      decls.contains `Cluster.target_of_sections &&
      decls.contains `Bond.paths && decls.contains `Bond.good_bound &&
      decls.contains `Bond.physical && decls.contains `Bond.probe &&
      decls.contains `Bond.comparison && decls.contains `Bond.mass_estimate &&
      decls.contains `Bond.probability && decls.contains `Bond.decay &&
      decls.contains `Bond.exponential && decls.contains `Bond.eventually_large &&
      decls.contains `Bond.mixed && decls.contains `Bond.complexity &&
      decls.contains `Bond.running && decls.contains `Bond.project_zero &&
      decls.contains `Bond.attain && decls.contains `Bond.optimal &&
      decls.contains `Bond.minimum && decls.contains `Bond.cost_le &&
      decls.contains `Bond.deficit && decls.contains `Bond.too_short &&
      decls.contains `Bond.target_of_projection &&
      decls.contains `Chess.tilted_double && decls.contains `Chess.tilted_bound &&
      decls.contains `Chess.joint_moment && decls.contains `Chess.face_tail_small &&
      decls.contains `Chess.mixed_integral && decls.contains `Chess.contours &&
      decls.contains `Chess.decode && decls.contains `Chess.score_moment &&
      decls.contains `Chess.exponential && decls.contains `Chess.obstruction &&
      decls.contains `Chess.signed_limit && decls.contains `Chess.impossible &&
      decls.contains `Frost.doubling && decls.contains `Frost.budget &&
      decls.contains `Frost.information_uniform && decls.contains `Frost.physical_rate &&
      decls.contains `Frost.scaled_tail && decls.contains `Frost.ribbon_tail &&
      decls.contains `Frost.clean_loss && decls.contains `Frost.restricted_bound &&
      decls.contains `Frost.test_iff && decls.contains `Frost.target_of_restricted &&
      decls.contains `Count.split && decls.contains `Count.gram &&
      decls.contains `Count.normalized && decls.contains `Count.target &&
      decls.contains `Count.gram_linear && decls.contains `Count.uniform &&
      decls.contains `Count.difference_laplace && decls.contains `Count.spatial_static &&
      decls.contains `Count.recover_iff && decls.contains `Count.response_gap &&
      decls.contains `Count.short_gap && decls.contains `Count.growth &&
      decls.contains `Count.target_of_short && decls.contains `Count.paired_of_axes &&
      decls.contains `Count.target_of_axes && decls.contains `Count.box_eq &&
      decls.contains `Count.window_iff_excess && decls.contains `Count.window_iff_fixed &&
      decls.contains `Count.box_test && decls.contains `Count.target_of_boxes &&
      decls.contains `Count.split_token && decls.contains `Count.even_swap &&
      decls.contains `Count.dual_gram && decls.contains `Count.rotated_growth &&
      decls.contains `Count.boxes_decay && decls.contains `Count.target_of_rotation &&
      decls.contains `Count.info_ratio && decls.contains `Count.boxes_of_info &&
      decls.contains `Count.info_growth && decls.contains `Count.target_of_info do
    throw (IO.userError "Missing the main conditional declarations")
  IO.println s!"Replaying {decls.size} local constants from {modules.length} modules"
  let checked ← env.replay decls
  for (name, _) in decls do
    if (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing declaration after replay {name}")
  IO.println "Kernel replay passed."
