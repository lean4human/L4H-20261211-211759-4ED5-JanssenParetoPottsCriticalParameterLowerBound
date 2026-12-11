import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (tau q : ℝ), 5 ≤ tau → 2 < q →
    let supportVolume := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ici 1)
    let paretoDensityOnSupport (w : ℝ) : ℝ := (tau - 1) * Real.rpow w (-tau)
    let meanWeight : ℝ :=
      MeasureTheory.integral supportVolume (fun w => w * paretoDensityOnSupport w)
    let F0 (t : ℝ) : ℝ :=
      (MeasureTheory.integral supportVolume (fun w =>
        w * ((Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1)) *
          paretoDensityOnSupport w)) / meanWeight
    let K (t : ℝ) : ℝ :=
      (MeasureTheory.integral supportVolume (fun w =>
        Real.log ((Real.exp (t * w) + q - 1) / q) * paretoDensityOnSupport w)) / meanWeight -
        (q - 1) / (2 * q) * t * F0 t - t / q
    ∀ t_c : ℝ, 0 < t_c → K t_c = 0 →
      2 * ((tau - 5) / (tau - 4)) * Real.log (q - 1) < t_c
