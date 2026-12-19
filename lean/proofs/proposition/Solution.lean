import Target

open MeasureTheory Filter

private noncomputable def h4ED5 (q x : ℝ) : ℝ :=
  Real.log ((Real.exp x + q - 1) / q) -
    (q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1)) - x / q

private noncomputable def h'4ED5 (q x : ℝ) : ℝ :=
  (q - 1) / (2 * q) * ((Real.exp x - 1) / (Real.exp x + q - 1)) -
    (q - 1) / 2 * x * Real.exp x / (Real.exp x + q - 1) ^ 2

private noncomputable def h''4ED5 (q x : ℝ) : ℝ :=
  (q - 1) / 2 * x * Real.exp x * (Real.exp x - (q - 1)) / (Real.exp x + q - 1) ^ 3

private noncomputable def f4ED5 (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3

private noncomputable def g4ED5 (u : ℝ) : ℝ :=
  f4ED5 u / u

private lemma h4ED5_zero (q : ℝ) (hq : 2 < q) : h4ED5 q 0 = 0 := by
  have hq0 : q ≠ 0 := by linarith
  simp [h4ED5, div_self hq0]

private lemma h'4ED5_zero (q : ℝ) : h'4ED5 q 0 = 0 := by
  simp [h'4ED5]

private lemma exp_add_q_sub_one_pos (q x : ℝ) (hq : 2 < q) : 0 < Real.exp x + q - 1 := by
  have hexp : 0 < Real.exp x := Real.exp_pos x
  linarith

private lemma hasDerivAt_h4ED5 (q x : ℝ) (hq : 2 < q) :
    HasDerivAt (h4ED5 q) (h'4ED5 q x) x := by
  have hq0 : q ≠ 0 := by linarith
  have hden : 0 < Real.exp x + q - 1 := exp_add_q_sub_one_pos q x hq
  have hden0 : Real.exp x + q - 1 ≠ 0 := ne_of_gt hden
  have h1 : HasDerivAt (fun t => Real.exp t + q - 1) (Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).add_const q).sub_const (1 : ℝ)
  have hlog : HasDerivAt (fun t => Real.log ((Real.exp t + q - 1) / q))
      ((Real.exp x / q) / ((Real.exp x + q - 1) / q)) x :=
    (h1.div_const q).log (div_ne_zero hden0 hq0)
  have hnum : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
  have hfrac : HasDerivAt (fun t => (Real.exp t - 1) / (Real.exp t + q - 1))
      ((Real.exp x * (Real.exp x + q - 1) - (Real.exp x - 1) * Real.exp x) /
        (Real.exp x + q - 1) ^ 2) x :=
    hnum.fun_div h1 hden0
  have hmul : HasDerivAt (fun t => (q - 1) / (2 * q) * t * ((Real.exp t - 1) / (Real.exp t + q - 1)))
      (((q - 1) / (2 * q) * 1) * ((Real.exp x - 1) / (Real.exp x + q - 1)) +
        ((q - 1) / (2 * q) * x) * ((Real.exp x * (Real.exp x + q - 1) - (Real.exp x - 1) * Real.exp x) /
          (Real.exp x + q - 1) ^ 2)) x :=
    ((hasDerivAt_id x).const_mul ((q - 1) / (2 * q))).fun_mul hfrac
  have h3 : HasDerivAt (fun t => t / q) (1 / q) x := (hasDerivAt_id x).div_const q
  have hall := (hlog.fun_sub hmul).fun_sub h3
  have heq : (Real.exp x / q) / ((Real.exp x + q - 1) / q) -
      (((q - 1) / (2 * q) * 1) * ((Real.exp x - 1) / (Real.exp x + q - 1)) +
        ((q - 1) / (2 * q) * x) * ((Real.exp x * (Real.exp x + q - 1) - (Real.exp x - 1) * Real.exp x) /
          (Real.exp x + q - 1) ^ 2)) - 1 / q = h'4ED5 q x := by
    unfold h'4ED5
    field_simp [hq0, hden0]
    ring
  rw [← heq]
  exact hall

private lemma hasDerivAt_h'4ED5 (q x : ℝ) (hq : 2 < q) :
    HasDerivAt (h'4ED5 q) (h''4ED5 q x) x := by
  have hq0 : q ≠ 0 := by linarith
  have hden : 0 < Real.exp x + q - 1 := exp_add_q_sub_one_pos q x hq
  have hden0 : Real.exp x + q - 1 ≠ 0 := ne_of_gt hden
  have h1 : HasDerivAt (fun t => Real.exp t + q - 1) (Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).add_const q).sub_const (1 : ℝ)
  have hnum1 : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
  have hterm1 : HasDerivAt (fun t => (q - 1) / (2 * q) * ((Real.exp t - 1) / (Real.exp t + q - 1)))
      ((q - 1) / (2 * q) *
        ((Real.exp x * (Real.exp x + q - 1) - (Real.exp x - 1) * Real.exp x) /
          (Real.exp x + q - 1) ^ 2)) x :=
    (hnum1.fun_div h1 hden0).const_mul ((q - 1) / (2 * q))
  have hnum2 : HasDerivAt (fun t => (q - 1) / 2 * t * Real.exp t)
      (((q - 1) / 2 * 1) * Real.exp x + ((q - 1) / 2 * x) * Real.exp x) x :=
    ((hasDerivAt_id x).const_mul ((q - 1) / 2)).fun_mul (Real.hasDerivAt_exp x)
  have hden2 : HasDerivAt (fun t => (Real.exp t + q - 1) ^ 2)
      (2 * (Real.exp x + q - 1) ^ 1 * Real.exp x) x :=
    h1.fun_pow 2
  have hterm2 := hnum2.fun_div hden2 (pow_ne_zero 2 hden0)
  have hall := hterm1.fun_sub hterm2
  have heq : (q - 1) / (2 * q) *
      ((Real.exp x * (Real.exp x + q - 1) - (Real.exp x - 1) * Real.exp x) /
        (Real.exp x + q - 1) ^ 2) -
      ((((q - 1) / 2 * 1) * Real.exp x + ((q - 1) / 2 * x) * Real.exp x) * (Real.exp x + q - 1) ^ 2 -
        ((q - 1) / 2 * x * Real.exp x) * (2 * (Real.exp x + q - 1) ^ 1 * Real.exp x)) /
        ((Real.exp x + q - 1) ^ 2) ^ 2 = h''4ED5 q x := by
    unfold h''4ED5
    field_simp [hq0, hden0]
    ring
  rw [← heq]
  exact hall

private lemma h''4ED5_eq_f (q y : ℝ) (hq : 2 < q) :
    h''4ED5 q y = y * f4ED5 (y - Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq10 : q - 1 ≠ 0 := ne_of_gt hq1
  have hexp : Real.exp (y - Real.log (q - 1)) = Real.exp y / (q - 1) := by
    rw [Real.exp_sub, Real.exp_log hq1]
  have hden1 : Real.exp y + q - 1 ≠ 0 := ne_of_gt (exp_add_q_sub_one_pos q y hq)
  have hden2 : Real.exp y / (q - 1) + 1 ≠ 0 := by
    have : 0 < Real.exp y / (q - 1) + 1 := by positivity
    exact ne_of_gt this
  unfold h''4ED5 f4ED5
  rw [hexp]
  field_simp [hq10, hden1, hden2]
  ring

private lemma f4ED5_neg (u : ℝ) : f4ED5 (-u) = -f4ED5 u := by
  unfold f4ED5
  rw [Real.exp_neg]
  have he : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have hd1 : Real.exp u + 1 ≠ 0 := by positivity
  have hd2 : (Real.exp u)⁻¹ + 1 ≠ 0 := by positivity
  field_simp [he, hd1, hd2]
  ring

private lemma f4ED5_pos {u : ℝ} (hu : 0 < u) : 0 < f4ED5 u := by
  unfold f4ED5
  have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h2 : 0 < Real.exp u := Real.exp_pos u
  have h3 : 0 < Real.exp u - 1 := by linarith
  have h4 : 0 < (Real.exp u + 1) ^ 3 := by positivity
  positivity

private lemma g4ED5_pos {u : ℝ} (hu : 0 < u) : 0 < g4ED5 u :=
  div_pos (f4ED5_pos hu) hu

private lemma continuous_f4ED5 : Continuous f4ED5 := by
  unfold f4ED5
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro u
    have : 0 < Real.exp u + 1 := by linarith [Real.exp_pos u]
    exact pow_ne_zero 3 (ne_of_gt this)

private lemma g4ED5_strictAntiOn : StrictAntiOn g4ED5 (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hcont : ContinuousAt g4ED5 x := by
      unfold g4ED5 f4ED5
      fun_prop (disch := positivity)
    exact hcont.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hden : 0 < Real.exp x + 1 := by linarith
    have hden0 : Real.exp x + 1 ≠ 0 := ne_of_gt hden
    have hnum : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.exp t * (Real.exp t - 1))
        (((1 / 2 : ℝ) * Real.exp x) * (Real.exp x - 1) + ((1 / 2 : ℝ) * Real.exp x) * Real.exp x) x :=
      ((Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)).fun_mul ((Real.hasDerivAt_exp x).sub_const 1)
    have hd : HasDerivAt (fun t => (Real.exp t + 1) ^ 3)
        (3 * (Real.exp x + 1) ^ 2 * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).add_const (1 : ℝ)).fun_pow 3
    have hf : HasDerivAt f4ED5 _ x := hnum.fun_div hd (pow_ne_zero 3 hden0)
    have hg : HasDerivAt g4ED5 _ x := hf.fun_div (hasDerivAt_id x) hx0
    rw [hg.deriv]
    have hsimp :
        (((((1 / 2 : ℝ) * Real.exp x) * (Real.exp x - 1) + ((1 / 2 : ℝ) * Real.exp x) * Real.exp x) *
          (Real.exp x + 1) ^ 3 -
          ((1 / 2 : ℝ) * Real.exp x * (Real.exp x - 1)) * (3 * (Real.exp x + 1) ^ 2 * Real.exp x)) /
          ((Real.exp x + 1) ^ 3) ^ 2 * x - f4ED5 x * 1) / x ^ 2 =
        Real.exp x * (x * (-(Real.exp x) ^ 2 + 4 * Real.exp x - 1) - ((Real.exp x) ^ 2 - 1)) /
          (2 * x ^ 2 * (Real.exp x + 1) ^ 4) := by
      unfold f4ED5
      field_simp [hx0, hden0]
      ring
    rw [hsimp]
    apply div_neg_of_neg_of_pos
    · apply mul_neg_of_pos_of_neg hexp
      have haux : 0 < Real.sinh x + x * Real.cosh x - 2 * x := by
        let φ : ℝ → ℝ := fun t => Real.sinh t + t * Real.cosh t - 2 * t
        have hφ0 : φ 0 = 0 := by simp [φ]
        have hmono : StrictMonoOn φ (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici 0)
          · exact ((Real.continuous_sinh.add (continuous_id.mul Real.continuous_cosh)).sub
              (continuous_const.mul continuous_id)).continuousOn
          · intro t ht
            rw [interior_Ici] at ht
            have htpos : 0 < t := ht
            have hd' : HasDerivAt φ (2 * (Real.cosh t - 1) + t * Real.sinh t) t := by
              have h1 := Real.hasDerivAt_sinh t
              have h2 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
              have h3 := (hasDerivAt_id t).const_mul (2 : ℝ)
              have h123 := (h1.fun_add h2).fun_sub h3
              have hval : Real.cosh t + (1 * Real.cosh t + id t * Real.sinh t) - 2 * 1 =
                  2 * (Real.cosh t - 1) + t * Real.sinh t := by simp only [id]; ring
              rw [← hval]
              exact h123
            rw [hd'.deriv]
            have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
            have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr htpos
            nlinarith
        have hxpos : 0 < x := hx
        have := hmono (le_refl (0 : ℝ)) (le_of_lt hxpos) hxpos
        simpa [φ, hφ0] using this
      have hrel : (Real.exp x) ^ 2 - 1 - x * (-(Real.exp x) ^ 2 + 4 * Real.exp x - 1) =
          2 * Real.exp x * (Real.sinh x + x * Real.cosh x - 2 * x) := by
        rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        have he0 : Real.exp x ≠ 0 := ne_of_gt hexp
        field_simp [he0]
        ring
      have hpos : 0 < 2 * Real.exp x * (Real.sinh x + x * Real.cosh x - 2 * x) := by positivity
      linarith
    · positivity

-- Part 2: W4ED5, G4ED5, D4ED5 and unique sign change of D4ED5
private noncomputable def W4ED5 (tau t y : ℝ) : ℝ :=
  if y ≤ t then
    t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))
  else
    y ^ (2 - tau) / ((tau - 1) * (tau - 2))

private noncomputable def G4ED5 (tau t y : ℝ) : ℝ :=
  y * W4ED5 tau t y

private noncomputable def D4ED5 (tau t x1 u : ℝ) : ℝ :=
  G4ED5 tau t (x1 + u) - if u ≤ x1 then G4ED5 tau t (x1 - u) else 0

private lemma G4ED5_zero (tau t : ℝ) : G4ED5 tau t 0 = 0 := by
  simp [G4ED5]

private lemma G4ED5_eq_head {tau t y : ℝ} (hy : y ≤ t) :
    G4ED5 tau t y = y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))) := by
  simp [G4ED5, W4ED5, hy]

private lemma G4ED5_eq_tail {tau t y : ℝ} (htau : 5 < tau) (hy0 : 0 < y) (hy : t ≤ y) :
    G4ED5 tau t y = y ^ (3 - tau) / ((tau - 1) * (tau - 2)) := by
  unfold G4ED5 W4ED5
  split_ifs with hyt
  · have heq : y = t := le_antisymm hyt hy
    subst heq
    have h1 : y ^ (2 - tau) = y * y ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
      congr 1; ring
    have h2 : y ^ (3 - tau) = y * (y * y ^ (1 - tau)) := by
      rw [← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
      rw [← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
      congr 1; ring
    rw [h1, h2]
    have hne1 : tau - 1 ≠ 0 := by linarith
    have hne2 : tau - 2 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  · have h3 : y * y ^ (2 - tau) = y ^ (3 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
      congr 1; ring
    rw [← mul_div_assoc, h3]

private lemma G4ED5_pos {tau t y : ℝ} (htau : 5 < tau) (ht : 0 < t) (hy : 0 < y) :
    0 < G4ED5 tau t y := by
  by_cases hyt : y ≤ t
  · rw [G4ED5_eq_head hyt]
    apply mul_pos hy
    have h1 : t ^ (2 - tau) = t * t ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]
      congr 1; ring
    rw [h1]
    have htp : 0 < t ^ (1 - tau) := Real.rpow_pos_of_pos ht _
    have hdiff : t * t ^ (1 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1)) =
        t ^ (1 - tau) * (t / (tau - 2) - y / (tau - 1)) := by ring
    rw [hdiff]
    apply mul_pos htp
    have hlt : y / (tau - 1) < t / (tau - 2) := by
      calc y / (tau - 1) ≤ t / (tau - 1) := div_le_div_of_nonneg_right hyt (by linarith)
        _ < t / (tau - 2) := div_lt_div_of_pos_left ht (by linarith) (by linarith)
    linarith
  · rw [G4ED5_eq_tail htau hy (le_of_not_ge hyt)]
    have hyp : 0 < y ^ (3 - tau) := Real.rpow_pos_of_pos hy _
    have hden : 0 < (tau - 1) * (tau - 2) := by nlinarith
    exact div_pos hyp hden

private lemma G4ED5_strictAntiOn_ge_ystar {tau t : ℝ} (htau : 5 < tau) (ht : 0 < t) :
    StrictAntiOn (G4ED5 tau t) (Set.Ici ((tau - 1) / (2 * (tau - 2)) * t)) := by
  set ystar : ℝ := (tau - 1) / (2 * (tau - 2)) * t
  have hystar_pos : 0 < ystar := by
    have : 0 < (tau - 1) / (2 * (tau - 2)) := div_pos (by linarith) (by linarith)
    exact mul_pos this ht
  have hystar_lt_t : ystar < t := by
    have hlt : (tau - 1) / (2 * (tau - 2)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    nlinarith
  have hanti_head : StrictAntiOn (G4ED5 tau t) (Set.Icc ystar t) := by
    intro a ha b hb hab
    rw [G4ED5_eq_head ha.2, G4ED5_eq_head hb.2]
    have h1 : t ^ (2 - tau) = t * t ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]
      congr 1; ring
    rw [h1]
    have htp : 0 < t ^ (1 - tau) := Real.rpow_pos_of_pos ht _
    have hfactor :
        a * (t * t ^ (1 - tau) / (tau - 2) - a * (t ^ (1 - tau) / (tau - 1))) -
        b * (t * t ^ (1 - tau) / (tau - 2) - b * (t ^ (1 - tau) / (tau - 1))) =
        (b - a) * (t ^ (1 - tau) / (tau - 1)) * (a + b - 2 * ystar) := by
      have hne1 : tau - 1 ≠ 0 := by linarith
      have hne2 : tau - 2 ≠ 0 := by linarith
      simp only [ystar]
      field_simp [hne1, hne2]
      ring
    have hpos : 0 < (b - a) * (t ^ (1 - tau) / (tau - 1)) * (a + b - 2 * ystar) := by
      have hba : 0 < b - a := by linarith
      have hcoef : 0 < t ^ (1 - tau) / (tau - 1) := div_pos htp (by linarith)
      have hsum : 0 < a + b - 2 * ystar := by linarith [ha.1, hb.1]
      positivity
    linarith
  have hanti_tail : StrictAntiOn (G4ED5 tau t) (Set.Ici t) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le ht ha
    have hb0 : 0 < b := lt_of_lt_of_le ht hb
    rw [G4ED5_eq_tail htau ha0 ha, G4ED5_eq_tail htau hb0 hb]
    apply div_lt_div_of_pos_right _ (by nlinarith)
    exact Real.rpow_lt_rpow_of_neg ha0 hab (by linarith)
  intro a ha b hb hab
  by_cases hat : a ≤ t
  · by_cases hbt : b ≤ t
    · exact hanti_head ⟨ha, hat⟩ ⟨hb, hbt⟩ hab
    · have htb : t < b := lt_of_not_ge hbt
      calc G4ED5 tau t b < G4ED5 tau t t := hanti_tail (le_refl t) (le_of_lt htb) htb
        _ ≤ G4ED5 tau t a := by
            rcases eq_or_lt_of_le hat with rfl | hlt
            · exact le_refl _
            · exact le_of_lt (hanti_head ⟨ha, hat⟩ ⟨le_of_lt hystar_lt_t, le_refl t⟩ hlt)
  · exact hanti_tail (le_of_not_ge hat) (le_trans (le_of_not_ge hat) (le_of_lt hab)) hab

private lemma exists_sign_change_D4ED5 {tau t x1 : ℝ}
    (htau : 5 < tau) (hx1 : 0 < x1) (ht : 0 < t)
    (htle : t ≤ 2 * ((tau - 5) / (tau - 4)) * x1) :
    ∃ u0 ∈ Set.Ioo 0 x1,
      (∀ u ∈ Set.Ioo 0 u0, D4ED5 tau t x1 u ≤ 0) ∧
      (∀ u ∈ Set.Ioi u0, 0 ≤ D4ED5 tau t x1 u) := by
  set ystar : ℝ := (tau - 1) / (2 * (tau - 2)) * t
  have hystar_pos : 0 < ystar := by
    have : 0 < (tau - 1) / (2 * (tau - 2)) := div_pos (by linarith) (by linarith)
    exact mul_pos this ht
  have hystar_lt_x1 : ystar < x1 := by
    have h1 : (tau - 1) / (2 * (tau - 2)) * (2 * ((tau - 5) / (tau - 4))) < 1 := by
      have hden : 0 < (tau - 2) * (tau - 4) := by nlinarith
      have hsimp : (tau - 1) / (2 * (tau - 2)) * (2 * ((tau - 5) / (tau - 4))) =
          ((tau - 1) * (tau - 5)) / ((tau - 2) * (tau - 4)) := by
        have hne2 : tau - 2 ≠ 0 := by linarith
        have hne4 : tau - 4 ≠ 0 := by linarith
        field_simp [hne2, hne4]
      rw [hsimp, div_lt_one hden]
      nlinarith
    calc ystar = (tau - 1) / (2 * (tau - 2)) * t := rfl
      _ ≤ (tau - 1) / (2 * (tau - 2)) * (2 * ((tau - 5) / (tau - 4)) * x1) := by
          apply mul_le_mul_of_nonneg_left htle (div_nonneg (by linarith) (by linarith))
      _ = ((tau - 1) / (2 * (tau - 2)) * (2 * ((tau - 5) / (tau - 4)))) * x1 := by ring
      _ < 1 * x1 := by nlinarith
      _ = x1 := one_mul x1
  have ht_lt_2x1 : t < 2 * x1 := by
    have hfrac : (tau - 5) / (tau - 4) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    nlinarith
  set uL : ℝ := max (x1 - ystar) (t - x1)
  have huL_pos : 0 < uL := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have huL_lt_x1 : uL < x1 := max_lt (by linarith) (by linarith)
  have hneg_left : ∀ u ∈ Set.Ioc 0 uL, D4ED5 tau t x1 u < 0 := by
    intro u hu
    have hux1 : u ≤ x1 := le_trans hu.2 (le_of_lt huL_lt_x1)
    unfold D4ED5
    simp only [hux1, ↓reduceIte]
    by_cases h1 : u ≤ x1 - ystar
    · have ha : ystar ≤ x1 - u := by linarith
      have hb : ystar ≤ x1 + u := by linarith [hu.1]
      have hlt : G4ED5 tau t (x1 + u) < G4ED5 tau t (x1 - u) :=
        G4ED5_strictAntiOn_ge_ystar htau ht ha hb (by linarith [hu.1])
      linarith
    · have h2 : u ≤ t - x1 := by
        have := hu.2
        simp only [uL, le_max_iff] at this
        exact this.resolve_left h1
      have hplus : x1 + u ≤ t := by linarith
      have hminus : x1 - u ≤ t := by linarith [hu.1]
      rw [G4ED5_eq_head hplus, G4ED5_eq_head hminus]
      have hpow : t ^ (2 - tau) = t * t ^ (1 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]
        congr 1; ring
      rw [hpow]
      have htp : 0 < t ^ (1 - tau) := Real.rpow_pos_of_pos ht _
      have hdiff :
          (x1 + u) * (t * t ^ (1 - tau) / (tau - 2) - (x1 + u) * (t ^ (1 - tau) / (tau - 1))) -
          (x1 - u) * (t * t ^ (1 - tau) / (tau - 2) - (x1 - u) * (t ^ (1 - tau) / (tau - 1))) =
          4 * u * (t ^ (1 - tau) / (tau - 1)) * (ystar - x1) := by
        have hne1 : tau - 1 ≠ 0 := by linarith
        have hne2 : tau - 2 ≠ 0 := by linarith
        simp only [ystar]
        field_simp [hne1, hne2]
        ring
      rw [hdiff]
      have hcoef : 0 < 4 * u * (t ^ (1 - tau) / (tau - 1)) := by
        have : 0 < t ^ (1 - tau) / (tau - 1) := div_pos htp (by linarith)
        have hu0 : 0 < u := hu.1
        positivity
      nlinarith
  -- On [uL, x1], D4ED5 is continuous and strictly convex!
  let ψ : ℝ → ℝ := fun u =>
    (x1 + u) ^ (3 - tau) / ((tau - 1) * (tau - 2)) -
    (x1 - u) * (t ^ (2 - tau) / (tau - 2) - (x1 - u) * (t ^ (1 - tau) / (tau - 1)))
  have hD_eq_ψ : ∀ u ∈ Set.Icc uL x1, D4ED5 tau t x1 u = ψ u := by
    intro u hu
    have hux1 : u ≤ x1 := hu.2
    have hplus_ge_t : t ≤ x1 + u := by
      have : t - x1 ≤ u := le_trans (le_max_right _ _) hu.1
      linarith
    have hplus_pos : 0 < x1 + u := lt_of_lt_of_le ht hplus_ge_t
    have hminus_le_t : x1 - u ≤ t := by
      have h1 : x1 - ystar ≤ u := le_trans (le_max_left _ _) hu.1
      have hystar_lt_t : ystar < t := by
        have hlt : (tau - 1) / (2 * (tau - 2)) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        nlinarith
      linarith
    unfold D4ED5
    simp only [hux1, ↓reduceIte]; rw [ G4ED5_eq_tail htau hplus_pos hplus_ge_t, G4ED5_eq_head hminus_le_t]
  have hψ_cont : ContinuousOn ψ (Set.Icc uL x1) := by
    intro u hu
    have hplus_pos : 0 < x1 + u := by linarith [hu.1, huL_pos]
    have h1 : ContinuousAt (fun v => (x1 + v) ^ (3 - tau) / ((tau - 1) * (tau - 2))) u := by
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (ne_of_gt hplus_pos))).div_const _
    have h2 : ContinuousAt (fun v => (x1 - v) * (t ^ (2 - tau) / (tau - 2) - (x1 - v) * (t ^ (1 - tau) / (tau - 1)))) u := by
      fun_prop
    exact (h1.sub h2).continuousWithinAt
  have hψ_uL : ψ uL < 0 := by
    rw [← hD_eq_ψ uL ⟨le_refl _, le_of_lt huL_lt_x1⟩]
    exact hneg_left uL ⟨huL_pos, le_refl _⟩
  have hψ_x1 : 0 < ψ x1 := by
    rw [← hD_eq_ψ x1 ⟨le_of_lt huL_lt_x1, le_refl _⟩]
    unfold D4ED5
    simp only [le_refl, ↓reduceIte]; rw [ sub_self, G4ED5_zero, sub_zero]
    exact G4ED5_pos htau ht (by linarith)
  have hmem : (0 : ℝ) ∈ Set.Icc (ψ uL) (ψ x1) := ⟨le_of_lt hψ_uL, le_of_lt hψ_x1⟩
  obtain ⟨u0, hu0_mem, hψ_u0⟩ := intermediate_value_Icc (le_of_lt huL_lt_x1) hψ_cont hmem
  have hu0_gt_uL : uL < u0 := by
    rcases eq_or_lt_of_le hu0_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hu0_lt_x1 : u0 < x1 := by
    rcases eq_or_lt_of_le hu0_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hψ_convex : ConvexOn ℝ (Set.Icc uL x1) ψ := by
    have h1 : ConvexOn ℝ (Set.Icc uL x1) (fun v => (x1 + v) ^ (3 - tau) / ((tau - 1) * (tau - 2))) := by
      apply convexOn_of_deriv2_nonneg (convex_Icc uL x1)
      · intro u hu
        have hplus_pos : 0 < x1 + u := by linarith [hu.1, huL_pos]
        exact (((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (ne_of_gt hplus_pos))).div_const _).continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hplus_pos : 0 < x1 + u := by linarith [hu.1, huL_pos]
        have hd : HasDerivAt (fun v => (x1 + v) ^ (3 - tau) / ((tau - 1) * (tau - 2)))
            (((3 - tau) * (x1 + u) ^ (3 - tau - 1)) / ((tau - 1) * (tau - 2))) u := by
          have ha : HasDerivAt (fun v => x1 + v) 1 u := by
            simpa using (hasDerivAt_id u).const_add x1
          simpa using (ha.rpow_const (Or.inl (ne_of_gt hplus_pos))).div_const ((tau - 1) * (tau - 2))
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hplus_pos : 0 < x1 + u := by linarith [hu.1, huL_pos]
        have heq_deriv : ∀ᶠ v in nhds u,
            deriv (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2))) v =
            ((3 - tau) * (x1 + v) ^ (2 - tau)) / ((tau - 1) * (tau - 2)) := by
          have hu1 : uL < u := hu.1
          filter_upwards [Ioi_mem_nhds (show (-x1 : ℝ) < u by linarith)] with v hv
          have hv' : -x1 < v := hv
          have hvpos : 0 < x1 + v := by linarith
          have ha : HasDerivAt (fun w => x1 + w) 1 v := by
            simpa using (hasDerivAt_id v).const_add x1
          have hd : HasDerivAt (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2)))
              (((3 - tau) * (x1 + v) ^ (3 - tau - 1)) / ((tau - 1) * (tau - 2))) v := by
            simpa using (ha.rpow_const (Or.inl (ne_of_gt hvpos))).div_const ((tau - 1) * (tau - 2))
          rw [hd.deriv]
          congr 3; ring
        have hd2 : HasDerivAt (fun v => ((3 - tau) * (x1 + v) ^ (2 - tau)) / ((tau - 1) * (tau - 2)))
            (((3 - tau) * ((2 - tau) * (x1 + u) ^ (2 - tau - 1))) / ((tau - 1) * (tau - 2))) u := by
          have ha : HasDerivAt (fun v => x1 + v) 1 u := by
            simpa using (hasDerivAt_id u).const_add x1
          simpa using ((ha.rpow_const (Or.inl (ne_of_gt hplus_pos))).const_mul (3 - tau)).div_const ((tau - 1) * (tau - 2))
        have hd2' : HasDerivAt (deriv (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2))))
            (((3 - tau) * ((2 - tau) * (x1 + u) ^ (2 - tau - 1))) / ((tau - 1) * (tau - 2))) u :=
          hd2.congr_of_eventuallyEq heq_deriv
        exact hd2'.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hplus_pos : 0 < x1 + u := by linarith [hu.1, huL_pos]
        have heq_deriv : ∀ᶠ v in nhds u,
            deriv (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2))) v =
            ((3 - tau) * (x1 + v) ^ (2 - tau)) / ((tau - 1) * (tau - 2)) := by
          have hu1 : uL < u := hu.1
          filter_upwards [Ioi_mem_nhds (show (-x1 : ℝ) < u by linarith)] with v hv
          have hv' : -x1 < v := hv
          have hvpos : 0 < x1 + v := by linarith
          have ha : HasDerivAt (fun w => x1 + w) 1 v := by
            simpa using (hasDerivAt_id v).const_add x1
          have hd : HasDerivAt (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2)))
              (((3 - tau) * (x1 + v) ^ (3 - tau - 1)) / ((tau - 1) * (tau - 2))) v := by
            simpa using (ha.rpow_const (Or.inl (ne_of_gt hvpos))).div_const ((tau - 1) * (tau - 2))
          rw [hd.deriv]
          congr 3; ring
        have hd2 : HasDerivAt (fun v => ((3 - tau) * (x1 + v) ^ (2 - tau)) / ((tau - 1) * (tau - 2)))
            (((3 - tau) * ((2 - tau) * (x1 + u) ^ (2 - tau - 1))) / ((tau - 1) * (tau - 2))) u := by
          have ha : HasDerivAt (fun v => x1 + v) 1 u := by
            simpa using (hasDerivAt_id u).const_add x1
          simpa using ((ha.rpow_const (Or.inl (ne_of_gt hplus_pos))).const_mul (3 - tau)).div_const ((tau - 1) * (tau - 2))
        have hd2' := hd2.congr_of_eventuallyEq heq_deriv
        have hderiv_eq : deriv (deriv (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2)))) u =
            ((3 - tau) * ((2 - tau) * (x1 + u) ^ (2 - tau - 1))) / ((tau - 1) * (tau - 2)) := hd2'.deriv
        change 0 ≤ deriv (deriv (fun w => (x1 + w) ^ (3 - tau) / ((tau - 1) * (tau - 2)))) u
        rw [hderiv_eq]
        have hpow : 0 ≤ (x1 + u) ^ (2 - tau - 1) := le_of_lt (Real.rpow_pos_of_pos hplus_pos _)
        have hnum : 0 ≤ (3 - tau) * ((2 - tau) * (x1 + u) ^ (2 - tau - 1)) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow)
        exact div_nonneg hnum (by nlinarith)
    have h2 : ConvexOn ℝ (Set.Icc uL x1)
        (fun v => -(x1 - v) * (t ^ (2 - tau) / (tau - 2) - (x1 - v) * (t ^ (1 - tau) / (tau - 1)))) := by
      refine ⟨convex_Icc uL x1, fun a _ b _ α β hα hβ hαβ => ?_⟩
      simp only [smul_eq_mul]
      have htp : 0 ≤ t ^ (1 - tau) / (tau - 1) :=
        div_nonneg (le_of_lt (Real.rpow_pos_of_pos ht _)) (by linarith)
      have hlin : x1 - (α * a + β * b) = α * (x1 - a) + β * (x1 - b) := by
        calc x1 - (α * a + β * b) = (α + β) * x1 - (α * a + β * b) := by rw [hαβ, one_mul]
          _ = α * (x1 - a) + β * (x1 - b) := by ring
      have hdiff :
          (α * (-(x1 - a) * (t ^ (2 - tau) / (tau - 2) - (x1 - a) * (t ^ (1 - tau) / (tau - 1)))) +
           β * (-(x1 - b) * (t ^ (2 - tau) / (tau - 2) - (x1 - b) * (t ^ (1 - tau) / (tau - 1))))) -
          (-(x1 - (α * a + β * b)) *
            (t ^ (2 - tau) / (tau - 2) - (x1 - (α * a + β * b)) * (t ^ (1 - tau) / (tau - 1)))) =
          α * β * (a - b) ^ 2 * (t ^ (1 - tau) / (tau - 1)) := by
        rw [hlin]
        have h1a : 1 - α = β := by linarith
        have h1b : 1 - β = α := by linarith
        have hsq : α * (x1 - a) ^ 2 + β * (x1 - b) ^ 2 - (α * (x1 - a) + β * (x1 - b)) ^ 2 =
            α * β * (a - b) ^ 2 := by
          have : α * (x1 - a) ^ 2 + β * (x1 - b) ^ 2 - (α * (x1 - a) + β * (x1 - b)) ^ 2 =
              α * (1 - α) * (x1 - a) ^ 2 + β * (1 - β) * (x1 - b) ^ 2 -
                2 * α * β * (x1 - a) * (x1 - b) := by ring
          rw [this, h1a, h1b]; ring
        linear_combination (t ^ (1 - tau) / (tau - 1)) * hsq
      have hnn : 0 ≤ α * β * (a - b) ^ 2 * (t ^ (1 - tau) / (tau - 1)) := by positivity
      linarith
    have hall := h1.add h2
    convert hall using 1
    ext v
    simp only [ψ, Pi.add_apply]
    ring
  refine ⟨u0, ⟨lt_trans huL_pos hu0_gt_uL, hu0_lt_x1⟩, ?_, ?_⟩
  · intro u hu
    by_cases hle : u ≤ uL
    · exact le_of_lt (hneg_left u ⟨hu.1, hle⟩)
    · have hu_mem : u ∈ Set.Icc uL x1 := ⟨le_of_not_ge hle, le_of_lt (lt_trans hu.2 hu0_lt_x1)⟩
      rw [hD_eq_ψ u hu_mem]
      -- u is a convex combination of uL and u0!
      have hden : 0 < u0 - uL := by linarith
      set lam : ℝ := (u - uL) / (u0 - uL)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hu_mem.1]) (le_of_lt hden)
      have hlam1 : 0 ≤ 1 - lam := by
        have hu2 : u < u0 := hu.2
        have : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
        linarith
      have hcomb : (1 - lam) • uL + lam • u0 = u := by
        simp only [smul_eq_mul, lam]
        field_simp [ne_of_gt hden]
        ring
      have hineq := hψ_convex.2 ⟨le_refl uL, le_of_lt huL_lt_x1⟩ hu0_mem hlam1 hlam0 (by ring)
      rw [hcomb, hψ_u0] at hineq
      simp only [smul_eq_mul, mul_zero, add_zero] at hineq
      have hnonpos : (1 - lam) * ψ uL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam1 (le_of_lt hψ_uL)
      linarith
  · intro u hu
    by_cases hux1 : u ≤ x1
    · have hu_mem : u ∈ Set.Icc uL x1 := ⟨le_of_lt (lt_trans hu0_gt_uL hu), hux1⟩
      rw [hD_eq_ψ u hu_mem]
      -- u0 is a convex combination of uL and u!
      have hu' : u0 < u := hu
      have hden : 0 < u - uL := by linarith
      set lam : ℝ := (u0 - uL) / (u - uL)
      have hlam0 : 0 < lam := div_pos (by linarith) hden
      have hlam1 : 0 < 1 - lam := by
        have : lam < 1 := (div_lt_one hden).mpr (by linarith)
        linarith
      have hcomb : (1 - lam) • uL + lam • u = u0 := by
        simp only [smul_eq_mul, lam]
        field_simp [ne_of_gt hden]
        ring
      have hineq := hψ_convex.2 ⟨le_refl uL, le_of_lt huL_lt_x1⟩ hu_mem (le_of_lt hlam1) (le_of_lt hlam0) (by ring)
      rw [hcomb, hψ_u0] at hineq
      simp only [smul_eq_mul] at hineq
      have hneg1 : (1 - lam) * ψ uL < 0 := mul_neg_of_pos_of_neg hlam1 hψ_uL
      nlinarith
    · unfold D4ED5
      have hu' : u0 < u := hu
      rw [ite_eq_right_iff.mpr (fun h => absurd h hux1), sub_zero]
      exact le_of_lt (G4ED5_pos htau ht (by linarith))


-- Helper lemmas for Ioi translation
private lemma integrableOn_Ioi_add_left {f : ℝ → ℝ} (c a : ℝ) :
    IntegrableOn (fun u => f (c + u)) (Set.Ioi a) ↔ IntegrableOn f (Set.Ioi (c + a)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have heq : Set.indicator (Set.Ioi a) (fun u => f (c + u)) =
      (Set.indicator (Set.Ioi (c + a)) f) ∘ (fun u => c + u) := by
    ext u
    simp only [Function.comp_apply]
    by_cases h : a < u
    · have hc : c + a < c + u := by linarith
      simp [Set.indicator_of_mem, h, hc]
    · have hc : ¬ c + a < c + u := by linarith
      simp [Set.indicator_of_notMem, h, hc]
  rw [heq]
  exact (measurePreserving_add_left volume c).integrable_comp_emb (measurableEmbedding_addLeft c)

private lemma integral_Ioi_add_left (f : ℝ → ℝ) (c a : ℝ) :
    ∫ u in Set.Ioi a, f (c + u) = ∫ y in Set.Ioi (c + a), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_left_eq_self (Set.indicator (Set.Ioi (c + a)) f) c]
  congr 1
  ext u
  by_cases h : a < u
  · have hc : c + a < c + u := by linarith
    simp [Set.indicator_of_mem, h, hc]
  · have hc : ¬ c + a < c + u := by linarith
    simp [Set.indicator_of_notMem, h, hc]

-- Part 3: Closed-form integrals of G4ED5(y) * (y - x1) and D4ED5(u) * u
private lemma integrableOn_G4ED5_mul_sub {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) :
    IntegrableOn (fun y => G4ED5 tau t y * (y - x1)) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt ht)).symm
  rw [hunion]
  apply IntegrableOn.union
  · have hcont : ContinuousOn (fun y => y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))) * (y - x1))
        (Set.Icc 0 t) := by fun_prop
    have hint : IntegrableOn (fun y => y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))) * (y - x1))
        (Set.Ioc 0 t) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioc
    dsimp only
    rw [G4ED5_eq_head hy.2]
  · have h1 : IntegrableOn (fun y : ℝ => y ^ (4 - tau)) (Set.Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    have h2 : IntegrableOn (fun y : ℝ => y ^ (3 - tau)) (Set.Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    have hcomb : IntegrableOn
        (fun y : ℝ => (y ^ (4 - tau) - x1 * y ^ (3 - tau)) / ((tau - 1) * (tau - 2)))
        (Set.Ioi t) := (h1.sub (h2.const_mul x1)).div_const ((tau - 1) * (tau - 2))
    refine hcomb.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    have hy0 : 0 < y := lt_trans ht hy
    rw [G4ED5_eq_tail htau hy0 (le_of_lt hy)]
    have hpow : y ^ (3 - tau) * y = y ^ (4 - tau) := by
      rw [mul_comm, ← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
      congr 1; ring
    have hnum : y ^ (3 - tau) * (y - x1) = y ^ (4 - tau) - x1 * y ^ (3 - tau) := by
      rw [mul_sub, hpow]; ring
    rw [div_mul_eq_mul_div, hnum]

private lemma integral_G4ED5_mul_sub {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) :
    ∫ y in Set.Ioi 0, G4ED5 tau t y * (y - x1) =
      t ^ (4 - tau) / (12 * (tau - 5)) * (t - 2 * ((tau - 5) / (tau - 4)) * x1) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt ht)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) := Set.Ioc_disjoint_Ioi_same
  have hint_all := integrableOn_G4ED5_mul_sub (x1 := x1) htau ht
  have hint1 : IntegrableOn (fun y => G4ED5 tau t y * (y - x1)) (Set.Ioc 0 t) :=
    hint_all.mono_set (Set.Ioc_subset_Ioi_self)
  have hint2 : IntegrableOn (fun y => G4ED5 tau t y * (y - x1)) (Set.Ioi t) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi (le_of_lt ht))
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hhead : ∫ y in Set.Ioc 0 t, G4ED5 tau t y * (y - x1) =
      t ^ (5 - tau) * (1 / (3 * (tau - 2)) - 1 / (4 * (tau - 1))) +
      x1 * t ^ (4 - tau) * (1 / (3 * (tau - 1)) - 1 / (2 * (tau - 2))) := by
    have hcongr : ∫ y in Set.Ioc 0 t, G4ED5 tau t y * (y - x1) =
        ∫ y in (0 : ℝ)..t, y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))) * (y - x1) := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      rw [G4ED5_eq_head hy.2]
    rw [hcongr]
    set a : ℝ := t ^ (2 - tau) / (tau - 2)
    set b : ℝ := t ^ (1 - tau) / (tau - 1)
    let F : ℝ → ℝ := fun y => -b * y ^ 4 / 4 + (a + b * x1) * y ^ 3 / 3 - a * x1 * y ^ 2 / 2
    have hFTC : ∫ y in (0 : ℝ)..t, y * (a - y * b) * (y - x1) = F t - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro y _
        have h1 : HasDerivAt (fun z => -b * z ^ 4 / 4) (-b * (4 * y ^ 3) / 4) y := by
          simpa using (((hasDerivAt_pow 4 y).const_mul (-b)).div_const 4)
        have h2 : HasDerivAt (fun z => (a + b * x1) * z ^ 3 / 3) ((a + b * x1) * (3 * y ^ 2) / 3) y := by
          simpa using (((hasDerivAt_pow 3 y).const_mul (a + b * x1)).div_const 3)
        have h3 : HasDerivAt (fun z => a * x1 * z ^ 2 / 2) (a * x1 * (2 * y) / 2) y := by
          simpa using (((hasDerivAt_pow 2 y).const_mul (a * x1)).div_const 2)
        have hd := (h1.fun_add h2).fun_sub h3
        have hval : -b * (4 * y ^ 3) / 4 + (a + b * x1) * (3 * y ^ 2) / 3 - a * x1 * (2 * y) / 2 =
            y * (a - y * b) * (y - x1) := by ring
        rw [← hval]
        exact hd
      · exact (by fun_prop : Continuous fun y => y * (a - y * b) * (y - x1)).intervalIntegrable 0 t
    rw [hFTC]
    simp only [F, a, b]
    have hp1 : t ^ (2 - tau) * t ^ 3 = t ^ (5 - tau) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht]; congr 1; norm_num; ring
    have hp2 : t ^ (1 - tau) * t ^ 4 = t ^ (5 - tau) := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht]; congr 1; norm_num; ring
    have hp3 : t ^ (2 - tau) * t ^ 2 = t ^ (4 - tau) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; norm_num; ring
    have hp4 : t ^ (1 - tau) * t ^ 3 = t ^ (4 - tau) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht]; congr 1; norm_num; ring
    have hne1 : tau - 1 ≠ 0 := by linarith
    have hne2 : tau - 2 ≠ 0 := by linarith
    calc
      -(t ^ (1 - tau) / (tau - 1)) * t ^ 4 / 4 +
          (t ^ (2 - tau) / (tau - 2) + t ^ (1 - tau) / (tau - 1) * x1) * t ^ 3 / 3 -
          t ^ (2 - tau) / (tau - 2) * x1 * t ^ 2 / 2 -
        (-(t ^ (1 - tau) / (tau - 1)) * 0 ^ 4 / 4 +
          (t ^ (2 - tau) / (tau - 2) + t ^ (1 - tau) / (tau - 1) * x1) * 0 ^ 3 / 3 -
          t ^ (2 - tau) / (tau - 2) * x1 * 0 ^ 2 / 2)
        = (t ^ (2 - tau) * t ^ 3) / (3 * (tau - 2)) - (t ^ (1 - tau) * t ^ 4) / (4 * (tau - 1)) +
          x1 * ((t ^ (1 - tau) * t ^ 3) / (3 * (tau - 1)) - (t ^ (2 - tau) * t ^ 2) / (2 * (tau - 2))) := by
            field_simp [hne1, hne2]; ring
      _ = t ^ (5 - tau) * (1 / (3 * (tau - 2)) - 1 / (4 * (tau - 1))) +
          x1 * t ^ (4 - tau) * (1 / (3 * (tau - 1)) - 1 / (2 * (tau - 2))) := by
            rw [hp1, hp2, hp3, hp4]; ring
  have htail : ∫ y in Set.Ioi t, G4ED5 tau t y * (y - x1) =
      (t ^ (5 - tau) / (tau - 5) - x1 * t ^ (4 - tau) / (tau - 4)) / ((tau - 1) * (tau - 2)) := by
    have hcongr : ∫ y in Set.Ioi t, G4ED5 tau t y * (y - x1) =
        ∫ y in Set.Ioi t, (y ^ (4 - tau) - x1 * y ^ (3 - tau)) / ((tau - 1) * (tau - 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      have hy0 : 0 < y := lt_trans ht hy
      rw [G4ED5_eq_tail htau hy0 (le_of_lt hy)]
      have hpow : y ^ (3 - tau) * y = y ^ (4 - tau) := by
        rw [mul_comm, ← Real.rpow_one_add' (le_of_lt hy0) (by linarith)]
        congr 1; ring
      have hnum : y ^ (3 - tau) * (y - x1) = y ^ (4 - tau) - x1 * y ^ (3 - tau) := by
        rw [mul_sub, hpow]; ring
      rw [div_mul_eq_mul_div, hnum]
    rw [hcongr, integral_div]
    have h1 : IntegrableOn (fun y : ℝ => y ^ (4 - tau)) (Set.Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    have h2 : IntegrableOn (fun y : ℝ => y ^ (3 - tau)) (Set.Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht
    rw [integral_sub h1 (h2.const_mul x1), integral_const_mul]
    rw [integral_Ioi_rpow_of_lt (by linarith) ht, integral_Ioi_rpow_of_lt (by linarith) ht]
    have he1 : 4 - tau + 1 = 5 - tau := by ring
    have he2 : 3 - tau + 1 = 4 - tau := by ring
    rw [he1, he2]
    have hne4 : tau - 4 ≠ 0 := by linarith
    have hne5 : tau - 5 ≠ 0 := by linarith
    have hne4' : 4 - tau ≠ 0 := by linarith
    have hne5' : 5 - tau ≠ 0 := by linarith
    have hne1 : tau - 1 ≠ 0 := by linarith
    have hne2 : tau - 2 ≠ 0 := by linarith
    field_simp [hne1, hne2, hne4, hne5, hne4', hne5']
    ring
  rw [hhead, htail]
  have hp5 : t ^ (5 - tau) = t * t ^ (4 - tau) := by
    rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]
    congr 1; ring
  rw [hp5]
  have hne1 : tau - 1 ≠ 0 := by linarith
  have hne2 : tau - 2 ≠ 0 := by linarith
  have hne4 : tau - 4 ≠ 0 := by linarith
  have hne5 : tau - 5 ≠ 0 := by linarith
  field_simp [hne1, hne2, hne4, hne5]
  ring

private lemma integrableOn_D4ED5_mul_id {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) (hx1 : 0 < x1) :
    IntegrableOn (fun u => D4ED5 tau t x1 u * u) (Set.Ioi 0) := by
  have hint_G := integrableOn_G4ED5_mul_sub (x1 := x1) htau ht
  have hint_plus : IntegrableOn (fun u => G4ED5 tau t (x1 + u) * u) (Set.Ioi 0) := by
    have hshift := (integrableOn_Ioi_add_left (f := fun y => G4ED5 tau t y * (y - x1)) x1 0).mpr
      (by simpa using hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1)))
    refine hshift.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; ring
  have hint_minus : IntegrableOn (fun u => (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u) (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x1 ∪ Set.Ioi x1 := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx1)).symm
    rw [hunion]
    apply IntegrableOn.union
    · have h0 : IntegrableOn (fun y => G4ED5 tau t y * (x1 - y)) (Set.Ioc 0 x1) := by
        have hsub_G : IntegrableOn _ (Set.Ioc 0 x1) := hint_G.mono_set Set.Ioc_subset_Ioi_self
        have := hsub_G.neg
        refine this.congr_fun (fun y _ => ?_) measurableSet_Ioc
        dsimp only [Pi.neg_apply]; ring
      have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr h0).comp_sub_left x1
      have hcomp'' : IntegrableOn (fun u => G4ED5 tau t (x1 - u) * (x1 - (x1 - u))) (Set.Ioc 0 x1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)]
        simpa [sub_self] using hcomp.symm
      refine hcomp''.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only; simp [hu.2]
    · refine (integrableOn_zero (s := Set.Ioi x1)).congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hnot : ¬ u ≤ x1 := not_le.mpr hu
      simp [hnot]
  have hsub := hint_plus.sub hint_minus
  refine hsub.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply, D4ED5]; ring

private lemma integral_D4ED5_mul_id {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) (hx1 : 0 < x1) :
    ∫ u in Set.Ioi 0, D4ED5 tau t x1 u * u = ∫ y in Set.Ioi 0, G4ED5 tau t y * (y - x1) := by
  have hint_G := integrableOn_G4ED5_mul_sub (x1 := x1) htau ht
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x1 ∪ Set.Ioi x1 := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx1)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x1) (Set.Ioi x1) := Set.Ioc_disjoint_Ioi_same
  have hint_G1 : IntegrableOn (fun y => G4ED5 tau t y * (y - x1)) (Set.Ioc 0 x1) :=
    hint_G.mono_set Set.Ioc_subset_Ioi_self
  have hint_G2 : IntegrableOn (fun y => G4ED5 tau t y * (y - x1)) (Set.Ioi x1) :=
    hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1))
  have hint_plus : IntegrableOn (fun u => G4ED5 tau t (x1 + u) * u) (Set.Ioi 0) := by
    have hshift := (integrableOn_Ioi_add_left (f := fun y => G4ED5 tau t y * (y - x1)) x1 0).mpr
      (by simpa using hint_G2)
    refine hshift.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; ring
  have hint_minus : IntegrableOn (fun u => (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u) (Set.Ioi 0) := by
    rw [hunion]
    apply IntegrableOn.union
    · have h0 : IntegrableOn (fun y => G4ED5 tau t y * (x1 - y)) (Set.Ioc 0 x1) :=
        hint_G1.neg.congr_fun (fun y _ => by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioc
      have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr h0).comp_sub_left x1
      have hcomp'' : IntegrableOn (fun u => G4ED5 tau t (x1 - u) * (x1 - (x1 - u))) (Set.Ioc 0 x1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)]
        simpa [sub_self] using hcomp.symm
      refine hcomp''.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only; simp [hu.2]
    · refine (integrableOn_zero (s := Set.Ioi x1)).congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hnot : ¬ u ≤ x1 := not_le.mpr hu
      simp [hnot]
  have hlhs_eq : ∫ u in Set.Ioi 0, D4ED5 tau t x1 u * u =
      (∫ u in Set.Ioi 0, G4ED5 tau t (x1 + u) * u) -
      ∫ u in Set.Ioi 0, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u := by
    rw [← integral_sub hint_plus hint_minus]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    unfold D4ED5; ring
  rw [hlhs_eq]
  have hplus_eq : ∫ u in Set.Ioi 0, G4ED5 tau t (x1 + u) * u =
      ∫ y in Set.Ioi x1, G4ED5 tau t y * (y - x1) := by
    have h1 := integral_Ioi_add_left (fun y => G4ED5 tau t y * (y - x1)) x1 0
    simp only [add_zero] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    ring
  have hminus_eq : ∫ u in Set.Ioi 0, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u =
      -(∫ y in Set.Ioc 0 x1, G4ED5 tau t y * (y - x1)) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_minus.mono_set Set.Ioc_subset_Ioi_self)
      (hint_minus.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1)))]
    have hzero : ∫ u in Set.Ioi x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u = 0 := by
      have : ∫ u in Set.Ioi x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u = ∫ _ in Set.Ioi x1, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu => by
          have hnot : ¬ u ≤ x1 := not_le.mpr hu; simp [hnot])
      rw [this, integral_zero]
    rw [hzero, add_zero]
    have hcongr : ∫ u in Set.Ioc 0 x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * u =
        ∫ u in (0 : ℝ)..x1, G4ED5 tau t (x1 - u) * (x1 - (x1 - u)) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hx1)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      simp [hu.2]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun y => G4ED5 tau t y * (x1 - y)) x1]
    simp only [sub_self, sub_zero]
    rw [intervalIntegral.integral_of_le (le_of_lt hx1), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    ring
  rw [hplus_eq, hminus_eq, sub_neg_eq_add]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_G1 hint_G2, add_comm]

-- Part 4: Bounds on h, h', f and 1D FTC identity
private lemma abs_f4ED5_le (u : ℝ) : |f4ED5 u| ≤ 1 := by
  unfold f4ED5
  have he : 0 < Real.exp u := Real.exp_pos u
  have hd : 0 < Real.exp u + 1 := by linarith
  rw [abs_div, abs_of_pos (pow_pos hd 3)]
  rw [div_le_one (pow_pos hd 3)]
  have h1 : |Real.exp u - 1| ≤ Real.exp u + 1 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(1 / 2 : ℝ) * Real.exp u * (Real.exp u - 1)| =
      (1 / 2 : ℝ) * Real.exp u * |Real.exp u - 1| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos he]
  rw [h2]
  have h3 : (1 / 2 : ℝ) * Real.exp u * |Real.exp u - 1| ≤ (1 / 2 : ℝ) * Real.exp u * (Real.exp u + 1) := by
    nlinarith
  have h4 : (1 / 2 : ℝ) * Real.exp u * (Real.exp u + 1) ≤ (Real.exp u + 1) ^ 3 := by
    nlinarith [sq_nonneg (Real.exp u)]
  linarith

private lemma abs_h'4ED5_le (q x : ℝ) (hq : 2 < q) (hx : 0 ≤ x) :
    |h'4ED5 q x| ≤ 1 + (q - 1) / 2 * x := by
  unfold h'4ED5
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1e : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hd : 0 < Real.exp x + q - 1 := exp_add_q_sub_one_pos q x hq
  have hd1 : 1 ≤ Real.exp x + q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have ht1 : |(q - 1) / (2 * q) * ((Real.exp x - 1) / (Real.exp x + q - 1))| ≤ 1 := by
    have hnn : 0 ≤ (q - 1) / (2 * q) * ((Real.exp x - 1) / (Real.exp x + q - 1)) := by
      have : 0 ≤ Real.exp x - 1 := by linarith
      positivity
    rw [abs_of_nonneg hnn]
    have ha : (q - 1) / (2 * q) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hb : (Real.exp x - 1) / (Real.exp x + q - 1) ≤ 1 := by
      rw [div_le_one hd]; linarith
    nlinarith [div_nonneg (show 0 ≤ Real.exp x - 1 by linarith) (le_of_lt hd)]
  have ht2 : |(q - 1) / 2 * x * Real.exp x / (Real.exp x + q - 1) ^ 2| ≤ (q - 1) / 2 * x := by
    have hnn : 0 ≤ (q - 1) / 2 * x * Real.exp x / (Real.exp x + q - 1) ^ 2 := by positivity
    rw [abs_of_nonneg hnn, div_le_iff₀ (pow_pos hd 2)]
    have hsq : Real.exp x ≤ (Real.exp x + q - 1) ^ 2 := by nlinarith
    have hcoef : 0 ≤ (q - 1) / 2 * x := by positivity
    nlinarith
  calc |((q - 1) / (2 * q) * ((Real.exp x - 1) / (Real.exp x + q - 1)) -
        (q - 1) / 2 * x * Real.exp x / (Real.exp x + q - 1) ^ 2)|
      ≤ |(q - 1) / (2 * q) * ((Real.exp x - 1) / (Real.exp x + q - 1))| +
        |(q - 1) / 2 * x * Real.exp x / (Real.exp x + q - 1) ^ 2| := abs_sub _ _
    _ ≤ 1 + (q - 1) / 2 * x := by linarith

private lemma abs_h4ED5_le (q x : ℝ) (hq : 2 < q) (hx : 0 ≤ x) :
    |h4ED5 q x| ≤ 3 * x := by
  unfold h4ED5
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1e : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hd : 0 < Real.exp x + q - 1 := exp_add_q_sub_one_pos q x hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hlog : |Real.log ((Real.exp x + q - 1) / q)| ≤ x := by
    have hge1 : 1 ≤ (Real.exp x + q - 1) / q := by
      rw [one_le_div (by linarith)]; linarith
    have hle_e : (Real.exp x + q - 1) / q ≤ Real.exp x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [abs_of_nonneg (Real.log_nonneg hge1)]
    calc Real.log ((Real.exp x + q - 1) / q) ≤ Real.log (Real.exp x) :=
          Real.log_le_log (by linarith) hle_e
      _ = x := Real.log_exp x
  have hterm2 : |(q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1))| ≤ x := by
    have hnn : 0 ≤ (q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1)) := by
      have : 0 ≤ Real.exp x - 1 := by linarith
      positivity
    rw [abs_of_nonneg hnn]
    have ha : (q - 1) / (2 * q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hb : (Real.exp x - 1) / (Real.exp x + q - 1) ≤ 1 := by rw [div_le_one hd]; linarith
    have h1 : (q - 1) / (2 * q) * x ≤ x := by nlinarith
    have h2 : 0 ≤ (q - 1) / (2 * q) * x := by positivity
    nlinarith
  have hterm3 : |x / q| ≤ x := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self hx (by linarith)
  calc |Real.log ((Real.exp x + q - 1) / q) -
        (q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1)) - x / q|
      ≤ |Real.log ((Real.exp x + q - 1) / q) -
        (q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1))| + |x / q| := abs_sub _ _
    _ ≤ |Real.log ((Real.exp x + q - 1) / q)| +
        |(q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1))| + |x / q| := by
        linarith [abs_sub (Real.log ((Real.exp x + q - 1) / q))
          ((q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1)))]
    _ ≤ 3 * x := by linarith

private lemma integrableOn_G4ED5_mul_f {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) :
    IntegrableOn (fun y => G4ED5 tau t y * f4ED5 (y - x1)) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt ht)).symm
  rw [hunion]
  apply IntegrableOn.union
  · have hcont : ContinuousOn
        (fun y => y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1))) * f4ED5 (y - x1))
        (Set.Icc 0 t) := by
      have hc1 : Continuous (fun y : ℝ => y * (t ^ (2 - tau) / (tau - 2) - y * (t ^ (1 - tau) / (tau - 1)))) := by fun_prop
      have hc2 : Continuous (fun y : ℝ => f4ED5 (y - x1)) := continuous_f4ED5.comp (continuous_id.sub continuous_const)
      exact (hc1.mul hc2).continuousOn
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun y hy => ?_) measurableSet_Ioc
    dsimp only; rw [G4ED5_eq_head hy.2]
  · have hdom : IntegrableOn (fun y : ℝ => y ^ (3 - tau) / ((tau - 1) * (tau - 2))) (Set.Ioi t) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ht).div_const _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun y => y ^ (3 - tau) / ((tau - 1) * (tau - 2)) * f4ED5 (y - x1)) (Set.Ioi t) := by
        intro y hy
        have hy0 : 0 < y := lt_trans ht hy
        have h1 : ContinuousAt (fun z : ℝ => z ^ (3 - tau) / ((tau - 1) * (tau - 2))) y :=
          (continuousAt_id.rpow_const (Or.inl (ne_of_gt hy0))).div_const _
        have h2 : ContinuousAt (fun z : ℝ => f4ED5 (z - x1)) y :=
          (continuous_f4ED5.comp (continuous_id.sub continuous_const)).continuousAt
        exact (h1.mul h2).continuousWithinAt
      have hm : AEStronglyMeasurable (fun y => y ^ (3 - tau) / ((tau - 1) * (tau - 2)) * f4ED5 (y - x1))
          (volume.restrict (Set.Ioi t)) := hcont.aestronglyMeasurable measurableSet_Ioi
      refine hm.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_))
      dsimp only
      rw [G4ED5_eq_tail htau (lt_trans ht hy) (le_of_lt hy)]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : 0 < y := lt_trans ht hy
      rw [G4ED5_eq_tail htau hy0 (le_of_lt hy), Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ y ^ (3 - tau) / ((tau - 1) * (tau - 2)) :=
        div_nonneg (le_of_lt (Real.rpow_pos_of_pos hy0 _)) (by nlinarith)
      rw [abs_of_nonneg hpos]
      calc y ^ (3 - tau) / ((tau - 1) * (tau - 2)) * |f4ED5 (y - x1)|
          ≤ y ^ (3 - tau) / ((tau - 1) * (tau - 2)) * 1 :=
            mul_le_mul_of_nonneg_left (abs_f4ED5_le _) hpos
        _ = y ^ (3 - tau) / ((tau - 1) * (tau - 2)) := mul_one _

private lemma integrableOn_h4ED5_rpow {tau q t : ℝ} (htau : 5 < tau) (hq : 2 < q) (ht : 0 < t) :
    IntegrableOn (fun x => h4ED5 q x * x ^ (-tau)) (Set.Ioi t) := by
  have hdom : IntegrableOn (fun x : ℝ => 3 * x ^ (1 - tau)) (Set.Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul 3
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun x => h4ED5 q x * x ^ (-tau)) (Set.Ioi t) := by
      intro x hx
      have hx0 : 0 < x := lt_trans ht hx
      have h1 : ContinuousAt (h4ED5 q) x := (hasDerivAt_h4ED5 q x hq).continuousAt
      have h2 : ContinuousAt (fun z : ℝ => z ^ (-tau)) x :=
        continuousAt_id.rpow_const (Or.inl (ne_of_gt hx0))
      exact (h1.mul h2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := lt_trans ht hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hpow : x * x ^ (-tau) = x ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt hx0) (by linarith), sub_eq_add_neg]
    calc |h4ED5 q x| * x ^ (-tau) ≤ (3 * x) * x ^ (-tau) :=
          mul_le_mul_of_nonneg_right (abs_h4ED5_le q x hq (le_of_lt hx0))
            (le_of_lt (Real.rpow_pos_of_pos hx0 _))
      _ = 3 * (x * x ^ (-tau)) := by ring
      _ = 3 * x ^ (1 - tau) := by rw [hpow]

private lemma integral_Ioi_h4ED5_eq {tau q t : ℝ} (htau : 5 < tau) (hq : 2 < q) (ht : 0 < t) :
    ∫ x in Set.Ioi t, h4ED5 q x * x ^ (-tau) =
      ∫ y in Set.Ioi 0, G4ED5 tau t y * f4ED5 (y - Real.log (q - 1)) := by
  -- Step 1: 1D FTC on (t, ∞) for P(x) = -h(x) x^(1-tau)/(tau-1) - h'(x) x^(2-tau)/((tau-1)(tau-2))
  let P : ℝ → ℝ := fun x =>
    -(h4ED5 q x * x ^ (1 - tau) / (tau - 1)) -
      h'4ED5 q x * x ^ (2 - tau) / ((tau - 1) * (tau - 2))
  have hne1 : tau - 1 ≠ 0 := by linarith
  have hne2 : tau - 2 ≠ 0 := by linarith
  have hP_deriv : ∀ x ∈ Set.Ioi t,
      HasDerivAt P (h4ED5 q x * x ^ (-tau) - h''4ED5 q x * (x ^ (2 - tau) / ((tau - 1) * (tau - 2)))) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans ht hx
    have h1 := hasDerivAt_h4ED5 q x hq
    have h2 := hasDerivAt_h'4ED5 q x hq
    have hp1 : HasDerivAt (fun z : ℝ => z ^ (1 - tau)) ((1 - tau) * x ^ (-tau)) x := by
      have h0 := (hasDerivAt_id x).rpow_const (p := 1 - tau) (Or.inl (ne_of_gt hx0))
      have he : 1 - tau - 1 = -tau := by ring
      simpa [he] using h0
    have hp2 : HasDerivAt (fun z : ℝ => z ^ (2 - tau)) ((2 - tau) * x ^ (1 - tau)) x := by
      have h0 := (hasDerivAt_id x).rpow_const (p := 2 - tau) (Or.inl (ne_of_gt hx0))
      have he : 2 - tau - 1 = 1 - tau := by ring
      simpa [he] using h0
    have ht1 : HasDerivAt (fun z => -(h4ED5 q z * z ^ (1 - tau) / (tau - 1)))
        (-((h'4ED5 q x * x ^ (1 - tau) + h4ED5 q x * ((1 - tau) * x ^ (-tau))) / (tau - 1))) x :=
      ((h1.fun_mul hp1).div_const (tau - 1)).neg
    have ht2 : HasDerivAt (fun z => h'4ED5 q z * z ^ (2 - tau) / ((tau - 1) * (tau - 2)))
        ((h''4ED5 q x * x ^ (2 - tau) + h'4ED5 q x * ((2 - tau) * x ^ (1 - tau))) / ((tau - 1) * (tau - 2))) x :=
      (h2.fun_mul hp2).div_const ((tau - 1) * (tau - 2))
    have hall := ht1.fun_sub ht2
    have hval :
        -((h'4ED5 q x * x ^ (1 - tau) + h4ED5 q x * ((1 - tau) * x ^ (-tau))) / (tau - 1)) -
        (h''4ED5 q x * x ^ (2 - tau) + h'4ED5 q x * ((2 - tau) * x ^ (1 - tau))) / ((tau - 1) * (tau - 2)) =
        h4ED5 q x * x ^ (-tau) - h''4ED5 q x * (x ^ (2 - tau) / ((tau - 1) * (tau - 2))) := by
      field_simp [hne1, hne2]
      ring
    rw [← hval]
    exact hall
  have hP_cont : ContinuousWithinAt P (Set.Ici t) t := by
    have h1 : ContinuousAt (h4ED5 q) t := (hasDerivAt_h4ED5 q t hq).continuousAt
    have h2 : ContinuousAt (h'4ED5 q) t := (hasDerivAt_h'4ED5 q t hq).continuousAt
    have hp1 : ContinuousAt (fun z : ℝ => z ^ (1 - tau)) t :=
      continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))
    have hp2 : ContinuousAt (fun z : ℝ => z ^ (2 - tau)) t :=
      continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))
    exact ((((h1.mul hp1).div_const _).neg).sub ((h2.mul hp2).div_const _)).continuousWithinAt
  have hP_tendsto : Tendsto P atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => h4ED5 q x * x ^ (1 - tau) / (tau - 1)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have : Tendsto (fun x : ℝ => (3 / (tau - 1)) * x ^ (2 - tau)) atTop (nhds ((3 / (tau - 1)) * 0)) := by
          have h0 : Tendsto (fun x : ℝ => x ^ (-(tau - 2))) atTop (nhds 0) :=
            tendsto_rpow_neg_atTop (by linarith)
          have h1 : Tendsto (fun x : ℝ => x ^ (2 - tau)) atTop (nhds 0) := by
            convert h0 using 1; ext x; congr 1; ring
          exact h1.const_mul _
        simpa using this)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _),
        abs_of_pos (show 0 < tau - 1 by linarith)]
      have hpow : x * x ^ (1 - tau) = x ^ (2 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt hx) (by linarith)]; congr 1; ring
      calc |h4ED5 q x| * x ^ (1 - tau) / (tau - 1)
          ≤ (3 * x) * x ^ (1 - tau) / (tau - 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_right (abs_h4ED5_le q x hq (le_of_lt hx))
              (le_of_lt (Real.rpow_pos_of_pos hx _))
        _ = (3 / (tau - 1)) * (x * x ^ (1 - tau)) := by ring
        _ = (3 / (tau - 1)) * x ^ (2 - tau) := by rw [hpow]
    have h2 : Tendsto (fun x : ℝ => h'4ED5 q x * x ^ (2 - tau) / ((tau - 1) * (tau - 2))) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have hlim1 : Tendsto (fun x : ℝ => x ^ (2 - tau) / ((tau - 1) * (tau - 2))) atTop (nhds 0) := by
          have h0 : Tendsto (fun x : ℝ => x ^ (-(tau - 2))) atTop (nhds 0) :=
            tendsto_rpow_neg_atTop (by linarith)
          have h1 : Tendsto (fun x : ℝ => x ^ (2 - tau)) atTop (nhds 0) := by
            convert h0 using 1; ext x; congr 1; ring
          simpa using h1.div_const ((tau - 1) * (tau - 2))
        have hlim2 : Tendsto (fun x : ℝ => ((q - 1) / 2 / ((tau - 1) * (tau - 2))) * x ^ (3 - tau)) atTop (nhds 0) := by
          have h0 : Tendsto (fun x : ℝ => x ^ (-(tau - 3))) atTop (nhds 0) :=
            tendsto_rpow_neg_atTop (by linarith)
          have h1 : Tendsto (fun x : ℝ => x ^ (3 - tau)) atTop (nhds 0) := by
            convert h0 using 1; ext x; congr 1; ring
          simpa using h1.const_mul ((q - 1) / 2 / ((tau - 1) * (tau - 2)))
        simpa using hlim1.add hlim2)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _),
        abs_of_pos (show 0 < (tau - 1) * (tau - 2) by nlinarith)]
      have hpow : x * x ^ (2 - tau) = x ^ (3 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt hx) (by linarith)]; congr 1; ring
      calc |h'4ED5 q x| * x ^ (2 - tau) / ((tau - 1) * (tau - 2))
          ≤ (1 + (q - 1) / 2 * x) * x ^ (2 - tau) / ((tau - 1) * (tau - 2)) := by
            apply div_le_div_of_nonneg_right _ (by nlinarith)
            exact mul_le_mul_of_nonneg_right (abs_h'4ED5_le q x hq (le_of_lt hx))
              (le_of_lt (Real.rpow_pos_of_pos hx _))
        _ = x ^ (2 - tau) / ((tau - 1) * (tau - 2)) +
            ((q - 1) / 2 / ((tau - 1) * (tau - 2))) * (x * x ^ (2 - tau)) := by ring
        _ = x ^ (2 - tau) / ((tau - 1) * (tau - 2)) +
            ((q - 1) / 2 / ((tau - 1) * (tau - 2))) * x ^ (3 - tau) := by rw [hpow]
    simpa [P] using h1.neg.sub h2
  have hint_h : IntegrableOn (fun x => h4ED5 q x * x ^ (-tau)) (Set.Ioi t) :=
    integrableOn_h4ED5_rpow htau hq ht
  have hint_G := integrableOn_G4ED5_mul_f (x1 := Real.log (q - 1)) htau ht
  have hint_tail : IntegrableOn (fun x => h''4ED5 q x * (x ^ (2 - tau) / ((tau - 1) * (tau - 2)))) (Set.Ioi t) := by
    refine (hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt ht))).congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [h''4ED5_eq_f q x hq, G4ED5_eq_tail htau (lt_trans ht hx) (le_of_lt hx)]
    have hpow : x * x ^ (2 - tau) = x ^ (3 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt (lt_trans ht hx)) (by linarith)]; congr 1; ring
    have heq : x * f4ED5 (x - Real.log (q - 1)) * (x ^ (2 - tau) / ((tau - 1) * (tau - 2))) =
        (x * x ^ (2 - tau)) / ((tau - 1) * (tau - 2)) * f4ED5 (x - Real.log (q - 1)) := by ring
    rw [heq, hpow]
  have hFTC_inf := integral_Ioi_of_hasDerivAt_of_tendsto hP_cont hP_deriv (hint_h.sub hint_tail) hP_tendsto
  rw [integral_sub hint_h hint_tail, zero_sub] at hFTC_inf
  -- Step 2: Express -P(t) as ∫ y in (0, t], G4ED5(y) * f4ED5(y - x1)
  have hht : h4ED5 q t = ∫ y in (0 : ℝ)..t, (t - y) * h''4ED5 q y := by
    let Q : ℝ → ℝ := fun y => h4ED5 q y + (t - y) * h'4ED5 q y
    have hQ : ∫ y in (0 : ℝ)..t, (t - y) * h''4ED5 q y = Q t - Q 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro y _
        have h1 := hasDerivAt_h4ED5 q y hq
        have h2 : HasDerivAt (fun z => t - z) (-1) y := by
          simpa using (hasDerivAt_const y t).fun_sub (hasDerivAt_id y)
        have h3 := hasDerivAt_h'4ED5 q y hq
        have hall := h1.fun_add (h2.fun_mul h3)
        have hval : h'4ED5 q y + ((-1) * h'4ED5 q y + (t - y) * h''4ED5 q y) = (t - y) * h''4ED5 q y := by ring
        rw [← hval]
        exact hall
      · have hcont : Continuous (fun y => (t - y) * h''4ED5 q y) := by
          have : (fun y => (t - y) * h''4ED5 q y) = fun y => (t - y) * (y * f4ED5 (y - Real.log (q - 1))) := by
            ext y; rw [h''4ED5_eq_f q y hq]
          rw [this]
          exact ((continuous_const.sub continuous_id).mul (continuous_id.mul
            (continuous_f4ED5.comp (continuous_id.sub continuous_const))))
        exact hcont.intervalIntegrable 0 t
    simp only [Q, sub_self, zero_mul, add_zero, h4ED5_zero q hq, h'4ED5_zero q, mul_zero] at hQ
    linarith
  have hh't : h'4ED5 q t = ∫ y in (0 : ℝ)..t, h''4ED5 q y := by
    have hQ : ∫ y in (0 : ℝ)..t, h''4ED5 q y = h'4ED5 q t - h'4ED5 q 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro y _; exact hasDerivAt_h'4ED5 q y hq
      · have hcont : Continuous (h''4ED5 q) := by
          have : h''4ED5 q = fun y => y * f4ED5 (y - Real.log (q - 1)) := by
            ext y; rw [h''4ED5_eq_f q y hq]
          rw [this]
          exact continuous_id.mul (continuous_f4ED5.comp (continuous_id.sub continuous_const))
        exact hcont.intervalIntegrable 0 t
    rw [h'4ED5_zero q, sub_zero] at hQ
    exact hQ.symm
  have hhead_eq : -P t = ∫ y in Set.Ioc 0 t, G4ED5 tau t y * f4ED5 (y - Real.log (q - 1)) := by
    have hcont1 : Continuous (fun y => (t - y) * h''4ED5 q y) := by
      have : (fun y => (t - y) * h''4ED5 q y) = fun y => (t - y) * (y * f4ED5 (y - Real.log (q - 1))) := by
        ext y; rw [h''4ED5_eq_f q y hq]
      rw [this]
      exact ((continuous_const.sub continuous_id).mul (continuous_id.mul
        (continuous_f4ED5.comp (continuous_id.sub continuous_const))))
    have hcont2 : Continuous (h''4ED5 q) := by
      have : h''4ED5 q = fun y => y * f4ED5 (y - Real.log (q - 1)) := by
        ext y; rw [h''4ED5_eq_f q y hq]
      rw [this]
      exact continuous_id.mul (continuous_f4ED5.comp (continuous_id.sub continuous_const))
    have hnegP : -P t =
        (t ^ (1 - tau) / (tau - 1)) * (∫ y in (0 : ℝ)..t, (t - y) * h''4ED5 q y) +
        (t ^ (2 - tau) / ((tau - 1) * (tau - 2))) * (∫ y in (0 : ℝ)..t, h''4ED5 q y) := by
      simp only [P, ← hht, ← hh't]; ring
    rw [hnegP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((hcont1.intervalIntegrable 0 t).const_mul _)
        ((hcont2.intervalIntegrable 0 t).const_mul _),
      intervalIntegral.integral_of_le (le_of_lt ht)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    rw [G4ED5_eq_head hy.2, h''4ED5_eq_f q y hq]
    have hpow : t ^ (2 - tau) = t * t ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt ht) (by linarith)]; congr 1; ring
    rw [hpow]
    field_simp [hne1, hne2]
    ring
  have htail_eq : ∫ x in Set.Ioi t, h''4ED5 q x * (x ^ (2 - tau) / ((tau - 1) * (tau - 2))) =
      ∫ y in Set.Ioi t, G4ED5 tau t y * f4ED5 (y - Real.log (q - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [h''4ED5_eq_f q y hq, G4ED5_eq_tail htau (lt_trans ht hy) (le_of_lt hy)]
    have hpow : y * y ^ (2 - tau) = y ^ (3 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt (lt_trans ht hy)) (by linarith)]; congr 1; ring
    have heq : y * f4ED5 (y - Real.log (q - 1)) * (y ^ (2 - tau) / ((tau - 1) * (tau - 2))) =
        (y * y ^ (2 - tau)) / ((tau - 1) * (tau - 2)) * f4ED5 (y - Real.log (q - 1)) := by ring
    rw [heq, hpow]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt ht)).symm
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_G.mono_set Set.Ioc_subset_Ioi_self) (hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt ht)))]
  linarith

private lemma integrableOn_D4ED5_mul_f {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) (hx1 : 0 < x1) :
    IntegrableOn (fun u => D4ED5 tau t x1 u * f4ED5 u) (Set.Ioi 0) := by
  have hint_G := integrableOn_G4ED5_mul_f (x1 := x1) htau ht
  have hint_plus : IntegrableOn (fun u => G4ED5 tau t (x1 + u) * f4ED5 u) (Set.Ioi 0) := by
    have hshift := (integrableOn_Ioi_add_left (f := fun y => G4ED5 tau t y * f4ED5 (y - x1)) x1 0).mpr
      (by simpa using hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1)))
    refine hshift.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; simp [add_sub_cancel_left]
  have hint_minus : IntegrableOn (fun u => (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u) (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x1 ∪ Set.Ioi x1 := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx1)).symm
    rw [hunion]
    apply IntegrableOn.union
    · have h0 : IntegrableOn (fun y => G4ED5 tau t y * f4ED5 (x1 - y)) (Set.Ioc 0 x1) := by
        have hsub_G : IntegrableOn _ (Set.Ioc 0 x1) := hint_G.mono_set Set.Ioc_subset_Ioi_self
        have := hsub_G.neg
        refine this.congr_fun (fun y _ => ?_) measurableSet_Ioc
        dsimp only [Pi.neg_apply]
        have : f4ED5 (y - x1) = -f4ED5 (x1 - y) := by
          rw [← f4ED5_neg]; congr 1; ring
        rw [this]; ring
      have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr h0).comp_sub_left x1
      have hcomp'' : IntegrableOn (fun u => G4ED5 tau t (x1 - u) * f4ED5 (x1 - (x1 - u))) (Set.Ioc 0 x1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)]
        simpa [sub_self] using hcomp.symm
      refine hcomp''.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only; simp [hu.2]
    · refine (integrableOn_zero (s := Set.Ioi x1)).congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hnot : ¬ u ≤ x1 := not_le.mpr hu
      simp [hnot]
  refine (hint_plus.sub hint_minus).congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply, D4ED5]; ring

private lemma integral_G4ED5_mul_f_eq_D {tau t x1 : ℝ} (htau : 5 < tau) (ht : 0 < t) (hx1 : 0 < x1) :
    ∫ y in Set.Ioi 0, G4ED5 tau t y * f4ED5 (y - x1) =
      ∫ u in Set.Ioi 0, D4ED5 tau t x1 u * f4ED5 u := by
  have hint_G := integrableOn_G4ED5_mul_f (x1 := x1) htau ht
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x1 ∪ Set.Ioi x1 := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx1)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x1) (Set.Ioi x1) := Set.Ioc_disjoint_Ioi_same
  have hint_G1 : IntegrableOn (fun y => G4ED5 tau t y * f4ED5 (y - x1)) (Set.Ioc 0 x1) :=
    hint_G.mono_set Set.Ioc_subset_Ioi_self
  have hint_G2 : IntegrableOn (fun y => G4ED5 tau t y * f4ED5 (y - x1)) (Set.Ioi x1) :=
    hint_G.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1))
  have hint_plus : IntegrableOn (fun u => G4ED5 tau t (x1 + u) * f4ED5 u) (Set.Ioi 0) := by
    have hshift := (integrableOn_Ioi_add_left (f := fun y => G4ED5 tau t y * f4ED5 (y - x1)) x1 0).mpr
      (by simpa using hint_G2)
    refine hshift.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only; simp [add_sub_cancel_left]
  have hint_minus : IntegrableOn (fun u => (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u) (Set.Ioi 0) := by
    rw [hunion]
    apply IntegrableOn.union
    · have h0 : IntegrableOn (fun y => G4ED5 tau t y * f4ED5 (x1 - y)) (Set.Ioc 0 x1) :=
        hint_G1.neg.congr_fun (fun y _ => by
          dsimp only [Pi.neg_apply]
          have : f4ED5 (y - x1) = -f4ED5 (x1 - y) := by rw [← f4ED5_neg]; congr 1; ring
          rw [this]; ring) measurableSet_Ioc
      have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)).mpr h0).comp_sub_left x1
      have hcomp'' : IntegrableOn (fun u => G4ED5 tau t (x1 - u) * f4ED5 (x1 - (x1 - u))) (Set.Ioc 0 x1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx1)]
        simpa [sub_self] using hcomp.symm
      refine hcomp''.congr_fun (fun u hu => ?_) measurableSet_Ioc
      dsimp only; simp [hu.2]
    · refine (integrableOn_zero (s := Set.Ioi x1)).congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hnot : ¬ u ≤ x1 := not_le.mpr hu
      simp [hnot]
  symm
  have hlhs_eq : ∫ u in Set.Ioi 0, D4ED5 tau t x1 u * f4ED5 u =
      (∫ u in Set.Ioi 0, G4ED5 tau t (x1 + u) * f4ED5 u) -
      ∫ u in Set.Ioi 0, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u := by
    rw [← integral_sub hint_plus hint_minus]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    unfold D4ED5; ring
  rw [hlhs_eq]
  have hplus_eq : ∫ u in Set.Ioi 0, G4ED5 tau t (x1 + u) * f4ED5 u =
      ∫ y in Set.Ioi x1, G4ED5 tau t y * f4ED5 (y - x1) := by
    have h1 := integral_Ioi_add_left (fun y => G4ED5 tau t y * f4ED5 (y - x1)) x1 0
    simp only [add_zero] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp [add_sub_cancel_left]
  have hminus_eq : ∫ u in Set.Ioi 0, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u =
      -(∫ y in Set.Ioc 0 x1, G4ED5 tau t y * f4ED5 (y - x1)) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_minus.mono_set Set.Ioc_subset_Ioi_self)
      (hint_minus.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx1)))]
    have hzero : ∫ u in Set.Ioi x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u = 0 := by
      have : ∫ u in Set.Ioi x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u = ∫ _ in Set.Ioi x1, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu => by
          have hnot : ¬ u ≤ x1 := not_le.mpr hu; simp [hnot])
      rw [this, integral_zero]
    rw [hzero, add_zero]
    have hcongr : ∫ u in Set.Ioc 0 x1, (if u ≤ x1 then G4ED5 tau t (x1 - u) else 0) * f4ED5 u =
        ∫ u in (0 : ℝ)..x1, G4ED5 tau t (x1 - u) * f4ED5 (x1 - (x1 - u)) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hx1)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      simp [hu.2]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun y => G4ED5 tau t y * f4ED5 (x1 - y)) x1]
    simp only [sub_self, sub_zero]
    rw [intervalIntegral.integral_of_le (le_of_lt hx1), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    have : f4ED5 (y - x1) = -f4ED5 (x1 - y) := by rw [← f4ED5_neg]; congr 1; ring
    rw [this]; ring
  rw [hplus_eq, hminus_eq, sub_neg_eq_add]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_G1 hint_G2, add_comm]

-- Part 5: Strict negativity of ∫ x in Set.Ioi t, h4ED5 q x * x ^ (-tau)
private lemma integral_Ioi_h4ED5_neg {tau q t : ℝ}
    (htau : 5 < tau) (hq : 2 < q) (ht : 0 < t)
    (htle : t ≤ 2 * ((tau - 5) / (tau - 4)) * Real.log (q - 1)) :
    ∫ x in Set.Ioi t, h4ED5 q x * x ^ (-tau) < 0 := by
  set x1 : ℝ := Real.log (q - 1)
  have hx1 : 0 < x1 := Real.log_pos (by linarith)
  rw [integral_Ioi_h4ED5_eq htau hq ht, integral_G4ED5_mul_f_eq_D htau ht hx1]
  obtain ⟨u0, hu0, hle0, hge0⟩ := exists_sign_change_D4ED5 htau hx1 ht htle
  have hu0_pos : 0 < u0 := hu0.1
  have hu0_lt_x1 : u0 < x1 := hu0.2
  have hg0_pos : 0 < g4ED5 u0 := g4ED5_pos hu0_pos
  have hint_Df := integrableOn_D4ED5_mul_f htau ht hx1
  have hint_Du := integrableOn_D4ED5_mul_id htau ht hx1
  have hint_gDu : IntegrableOn (fun u => g4ED5 u0 * (D4ED5 tau t x1 u * u)) (Set.Ioi 0) :=
    hint_Du.const_mul (g4ED5 u0)
  have hpointwise : ∀ u ∈ Set.Ioi (0 : ℝ), D4ED5 tau t x1 u * f4ED5 u ≤ g4ED5 u0 * (D4ED5 tau t x1 u * u) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hf_eq : f4ED5 u = u * g4ED5 u := by
      unfold g4ED5; field_simp [ne_of_gt hu_pos]
    rw [hf_eq]
    have hsub : g4ED5 u0 * (D4ED5 tau t x1 u * u) - D4ED5 tau t x1 u * (u * g4ED5 u) =
        D4ED5 tau t x1 u * u * (g4ED5 u0 - g4ED5 u) := by ring
    rcases lt_trichotomy u u0 with hlt | rfl | hgt
    · have hD : D4ED5 tau t x1 u ≤ 0 := hle0 u ⟨hu_pos, hlt⟩
      have hg : g4ED5 u0 < g4ED5 u := g4ED5_strictAntiOn hu_pos hu0_pos hlt
      have hnn : 0 ≤ D4ED5 tau t x1 u * u * (g4ED5 u0 - g4ED5 u) :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hD (le_of_lt hu_pos)) (by linarith)
      linarith
    · linarith
    · have hD : 0 ≤ D4ED5 tau t x1 u := hge0 u hgt
      have hg : g4ED5 u < g4ED5 u0 := g4ED5_strictAntiOn hu0_pos hu_pos hgt
      have hnn : 0 ≤ D4ED5 tau t x1 u * u * (g4ED5 u0 - g4ED5 u) :=
        mul_nonneg (mul_nonneg hD (le_of_lt hu_pos)) (by linarith)
      linarith
  -- Strict inequality by splitting Set.Ioi 0 into Ioc 0 (x1+1), Ioc (x1+1) (x1+2), Ioi (x1+2)
  have hlt_int : ∫ u in Set.Ioi 0, D4ED5 tau t x1 u * f4ED5 u <
      ∫ u in Set.Ioi 0, g4ED5 u0 * (D4ED5 tau t x1 u * u) := by
    have hs1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (x1 + 1) ∪ Set.Ioi (x1 + 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hs2 : Set.Ioi (x1 + 1) = Set.Ioc (x1 + 1) (x1 + 2) ∪ Set.Ioi (x1 + 2) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hsplit : ∀ (F : ℝ → ℝ), IntegrableOn F (Set.Ioi 0) →
        ∫ u in Set.Ioi 0, F u =
        (∫ u in Set.Ioc 0 (x1 + 1), F u) +
        (∫ u in Set.Ioc (x1 + 1) (x1 + 2), F u) +
        (∫ u in Set.Ioi (x1 + 2), F u) := by
      intro F hF
      rw [hs1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF.mono_set Set.Ioc_subset_Ioi_self) (hF.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
      rw [hs2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF.mono_set (fun u hu => lt_trans (by linarith : (0 : ℝ) < x1 + 1) hu.1))
        (hF.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
      ring
    rw [hsplit _ hint_Df, hsplit _ hint_gDu]
    have hm1 : ∫ u in Set.Ioc 0 (x1 + 1), D4ED5 tau t x1 u * f4ED5 u ≤
        ∫ u in Set.Ioc 0 (x1 + 1), g4ED5 u0 * (D4ED5 tau t x1 u * u) :=
      setIntegral_mono_on (hint_Df.mono_set Set.Ioc_subset_Ioi_self)
        (hint_gDu.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        (fun u hu => hpointwise u hu.1)
    have hm3 : ∫ u in Set.Ioi (x1 + 2), D4ED5 tau t x1 u * f4ED5 u ≤
        ∫ u in Set.Ioi (x1 + 2), g4ED5 u0 * (D4ED5 tau t x1 u * u) :=
      setIntegral_mono_on (hint_Df.mono_set (Set.Ioi_subset_Ioi (by linarith)))
        (hint_gDu.mono_set (Set.Ioi_subset_Ioi (by linarith))) measurableSet_Ioi
        (fun u hu => hpointwise u (lt_trans (by linarith : (0 : ℝ) < x1 + 2) hu))
    -- On (x1+1, x1+2], explicit positive gap eps!
    set eps : ℝ := G4ED5 tau t (2 * x1 + 2) * (x1 + 1) * (g4ED5 u0 - g4ED5 (x1 + 1))
    have heps_pos : 0 < eps := by
      have h1 : 0 < G4ED5 tau t (2 * x1 + 2) := G4ED5_pos htau ht (by linarith)
      have h2 : 0 < x1 + 1 := by linarith
      have h3 : g4ED5 (x1 + 1) < g4ED5 u0 := g4ED5_strictAntiOn hu0_pos (show (0 : ℝ) < x1 + 1 by linarith) (by linarith)
      have h4 : 0 < g4ED5 u0 - g4ED5 (x1 + 1) := by linarith
      positivity
    have hgap : ∀ u ∈ Set.Ioc (x1 + 1) (x1 + 2),
        D4ED5 tau t x1 u * f4ED5 u + eps ≤ g4ED5 u0 * (D4ED5 tau t x1 u * u) := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hnot : ¬ u ≤ x1 := by linarith [hu.1]
      have hDu : D4ED5 tau t x1 u = G4ED5 tau t (x1 + u) := by
        unfold D4ED5; simp [hnot]
      have hG_ge : G4ED5 tau t (2 * x1 + 2) ≤ G4ED5 tau t (x1 + u) := by
        have ht_lt_2x1 : t < 2 * x1 := by
          have : (tau - 5) / (tau - 4) < 1 := by rw [div_lt_one (by linarith)]; linarith
          nlinarith
        have h1 : t ≤ x1 + u := by linarith [hu.1]
        have h2 : t ≤ 2 * x1 + 2 := by linarith
        rw [G4ED5_eq_tail htau (by linarith [hu.1]) h1, G4ED5_eq_tail htau (by linarith) h2]
        apply div_le_div_of_nonneg_right _ (by nlinarith)
        rcases eq_or_lt_of_le (show x1 + u ≤ 2 * x1 + 2 by linarith [hu.2]) with heq | hlt
        · rw [heq]
        · exact le_of_lt (Real.rpow_lt_rpow_of_neg (by linarith [hu.1]) hlt (by linarith))
      have hg_le : g4ED5 u ≤ g4ED5 (x1 + 1) :=
        le_of_lt (g4ED5_strictAntiOn (show (0 : ℝ) < x1 + 1 by linarith) hu_pos hu.1)
      have hf_eq : f4ED5 u = u * g4ED5 u := by
        unfold g4ED5; field_simp [ne_of_gt hu_pos]
      rw [hf_eq, hDu]
      have hdiff : g4ED5 u0 * (G4ED5 tau t (x1 + u) * u) - G4ED5 tau t (x1 + u) * (u * g4ED5 u) =
          G4ED5 tau t (x1 + u) * u * (g4ED5 u0 - g4ED5 u) := by ring
      have hge1 : G4ED5 tau t (2 * x1 + 2) * (x1 + 1) ≤ G4ED5 tau t (x1 + u) * u := by
        apply mul_le_mul hG_ge (le_of_lt hu.1) (by linarith) (le_of_lt (G4ED5_pos htau ht (by linarith [hu.1])))
      have hge2 : g4ED5 u0 - g4ED5 (x1 + 1) ≤ g4ED5 u0 - g4ED5 u := by linarith
      have hge3 : eps ≤ G4ED5 tau t (x1 + u) * u * (g4ED5 u0 - g4ED5 u) := by
        apply mul_le_mul hge1 hge2
          (by have := g4ED5_strictAntiOn hu0_pos (show (0 : ℝ) < x1 + 1 by linarith) (by linarith : u0 < x1 + 1); linarith)
          (mul_nonneg (le_of_lt (G4ED5_pos htau ht (by linarith [hu.1]))) (le_of_lt hu_pos))
      linarith
    have hm2_le : ∫ u in Set.Ioc (x1 + 1) (x1 + 2), (D4ED5 tau t x1 u * f4ED5 u + eps) ≤
        ∫ u in Set.Ioc (x1 + 1) (x1 + 2), g4ED5 u0 * (D4ED5 tau t x1 u * u) :=
      setIntegral_mono_on
        ((hint_Df.mono_set (fun u hu => lt_trans (by linarith : (0 : ℝ) < x1 + 1) hu.1)).add
          (integrableOn_const (by simp)))
        (hint_gDu.mono_set (fun u hu => lt_trans (by linarith : (0 : ℝ) < x1 + 1) hu.1))
        measurableSet_Ioc hgap
    have hm2_add : ∫ u in Set.Ioc (x1 + 1) (x1 + 2), (D4ED5 tau t x1 u * f4ED5 u + eps) =
        (∫ u in Set.Ioc (x1 + 1) (x1 + 2), D4ED5 tau t x1 u * f4ED5 u) + eps := by
      rw [integral_add
        (hint_Df.mono_set (fun u hu => lt_trans (by linarith : (0 : ℝ) < x1 + 1) hu.1))
        (integrableOn_const (by simp))]
      simp; ring
    linarith
  have hle_zero : ∫ u in Set.Ioi 0, g4ED5 u0 * (D4ED5 tau t x1 u * u) ≤ 0 := by
    rw [integral_const_mul, integral_D4ED5_mul_id htau ht hx1, integral_G4ED5_mul_sub htau ht]
    have hfac : 0 < t ^ (4 - tau) / (12 * (tau - 5)) :=
      div_pos (Real.rpow_pos_of_pos ht _) (by linarith)
    have hbr : t - 2 * ((tau - 5) / (tau - 4)) * x1 ≤ 0 := by linarith
    have hprod : t ^ (4 - tau) / (12 * (tau - 5)) * (t - 2 * ((tau - 5) / (tau - 4)) * x1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hbr
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg0_pos) hprod
  linarith

-- Part 6: Connect K(t_c) to ∫ x in Set.Ioi t_c, h4ED5 q x * x ^ (-tau) and finish!
theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro tau q htau5 hq t_c ht_c hK
  rcases eq_or_lt_of_le htau5 with rfl | htau
  · simp [ht_c]
  by_contra hnot
  have htle : t_c ≤ 2 * ((tau - 5) / (tau - 4)) * Real.log (q - 1) := le_of_not_gt hnot
  -- Compute meanWeight
  have hmean : ∫ w in Set.Ici (1 : ℝ), w * ((tau - 1) * w ^ (-tau)) = (tau - 1) / (tau - 2) := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : ∫ w in Set.Ioi (1 : ℝ), w * ((tau - 1) * w ^ (-tau)) =
        ∫ w in Set.Ioi (1 : ℝ), (tau - 1) * w ^ (1 - tau) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
      have hw0 : 0 < w := lt_trans zero_lt_one hw
      have hpow : w * w ^ (-tau) = w ^ (1 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt hw0) (by linarith), sub_eq_add_neg]
      rw [← mul_left_comm, hpow]
    rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [Real.one_rpow]
    have hne : tau - 2 ≠ 0 := by linarith
    have hne' : 1 - tau + 1 ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  have hmean_pos : 0 < (tau - 1) / (tau - 2) := div_pos (by linarith) (by linarith)
  -- Integrability of the three terms in K(t_c)
  have hint_log : IntegrableOn
      (fun w => Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun w : ℝ => (t_c * (tau - 1)) * w ^ (1 - tau)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun w => Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))) (Set.Ioi 1) := by
        intro w hw
        have hw0 : 0 < w := lt_trans zero_lt_one hw
        have hd : 0 < Real.exp (t_c * w) + q - 1 := exp_add_q_sub_one_pos q (t_c * w) hq
        have h1 : ContinuousAt (fun z => Real.log ((Real.exp (t_c * z) + q - 1) / q)) w := by
          have ha : ContinuousAt (fun z => (Real.exp (t_c * z) + q - 1) / q) w := by fun_prop
          exact ha.log (div_ne_zero (ne_of_gt hd) (by linarith))
        have h2 : ContinuousAt (fun z : ℝ => (tau - 1) * z ^ (-tau)) w :=
          (continuousAt_id.rpow_const (Or.inl (ne_of_gt hw0))).const_mul _
        exact (h1.mul h2).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun w hw => ?_)
      have hw0 : 0 < w := lt_trans zero_lt_one hw
      have htw : 0 < t_c * w := mul_pos ht_c hw0
      have h1e : 1 ≤ Real.exp (t_c * w) := Real.one_le_exp (le_of_lt htw)
      have hge1 : 1 ≤ (Real.exp (t_c * w) + q - 1) / q := by
        rw [one_le_div (by linarith)]; linarith
      have hle_e : (Real.exp (t_c * w) + q - 1) / q ≤ Real.exp (t_c * w) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hlog : |Real.log ((Real.exp (t_c * w) + q - 1) / q)| ≤ t_c * w := by
        rw [abs_of_nonneg (Real.log_nonneg hge1)]
        calc Real.log ((Real.exp (t_c * w) + q - 1) / q) ≤ Real.log (Real.exp (t_c * w)) :=
              Real.log_le_log (by linarith) hle_e
          _ = t_c * w := Real.log_exp _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < tau - 1 by linarith),
        abs_of_pos (Real.rpow_pos_of_pos hw0 _)]
      have hpow : w * w ^ (-tau) = w ^ (1 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt hw0) (by linarith), sub_eq_add_neg]
      calc |Real.log ((Real.exp (t_c * w) + q - 1) / q)| * ((tau - 1) * w ^ (-tau))
          ≤ (t_c * w) * ((tau - 1) * w ^ (-tau)) :=
            mul_le_mul_of_nonneg_right hlog (mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos hw0 _)))
        _ = (t_c * (tau - 1)) * (w * w ^ (-tau)) := by ring
        _ = (t_c * (tau - 1)) * w ^ (1 - tau) := by rw [hpow]
  have hint_F0 : IntegrableOn
      (fun w => w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) * ((tau - 1) * w ^ (-tau)))
      (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun w : ℝ => (tau - 1) * w ^ (1 - tau)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun w => w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) * ((tau - 1) * w ^ (-tau)))
          (Set.Ioi 1) := by
        intro w hw
        have hw0 : 0 < w := lt_trans zero_lt_one hw
        have hd : Real.exp (t_c * w) + q - 1 ≠ 0 := ne_of_gt (exp_add_q_sub_one_pos q (t_c * w) hq)
        have h1 : ContinuousAt (fun z => z * ((Real.exp (t_c * z) - 1) / (Real.exp (t_c * z) + q - 1))) w := by
          fun_prop (disch := assumption)
        have h2 : ContinuousAt (fun z : ℝ => (tau - 1) * z ^ (-tau)) w :=
          (continuousAt_id.rpow_const (Or.inl (ne_of_gt hw0))).const_mul _
        exact (h1.mul h2).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun w hw => ?_)
      have hw0 : 0 < w := lt_trans zero_lt_one hw
      have h1e : 1 ≤ Real.exp (t_c * w) := Real.one_le_exp (le_of_lt (mul_pos ht_c hw0))
      have hd : 0 < Real.exp (t_c * w) + q - 1 := exp_add_q_sub_one_pos q (t_c * w) hq
      have hfr : |(Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hd)), div_le_one hd]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw0,
        abs_mul, abs_of_pos (show 0 < tau - 1 by linarith), abs_of_pos (Real.rpow_pos_of_pos hw0 _)]
      have hpow : w * w ^ (-tau) = w ^ (1 - tau) := by
        rw [← Real.rpow_one_add' (le_of_lt hw0) (by linarith), sub_eq_add_neg]
      calc w * |(Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)| * ((tau - 1) * w ^ (-tau))
          ≤ w * 1 * ((tau - 1) * w ^ (-tau)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos hw0 _)))
            exact mul_le_mul_of_nonneg_left hfr (le_of_lt hw0)
        _ = (tau - 1) * (w * w ^ (-tau)) := by ring
        _ = (tau - 1) * w ^ (1 - tau) := by rw [hpow]
  have hint_mean : IntegrableOn (fun w => w * ((tau - 1) * w ^ (-tau))) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun w : ℝ => (tau - 1) * w ^ (1 - tau)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.congr_fun (fun w hw => ?_) measurableSet_Ioi
    dsimp only
    have hw0 : 0 < w := lt_trans zero_lt_one hw
    have hpow : w * w ^ (-tau) = w ^ (1 - tau) := by
      rw [← Real.rpow_one_add' (le_of_lt hw0) (by linarith), sub_eq_add_neg]
    rw [← mul_left_comm, hpow]
  -- Rewrite K(t_c) * meanWeight = (tau - 1) * ∫ w in Ioi 1, h4ED5 q (t_c * w) * w ^ (-tau)
  have hK_eq : (∫ w in Set.Ioi (1 : ℝ), h4ED5 q (t_c * w) * w ^ (-tau)) = 0 := by
    have hcomb :
        ∫ w in Set.Ioi (1 : ℝ), ((tau - 1) * (h4ED5 q (t_c * w) * w ^ (-tau))) =
        (∫ w in Set.Ioi (1 : ℝ), Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))) -
        ((q - 1) / (2 * q) * t_c) *
          (∫ w in Set.Ioi (1 : ℝ), w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) *
            ((tau - 1) * w ^ (-tau))) -
        (t_c / q) * (∫ w in Set.Ioi (1 : ℝ), w * ((tau - 1) * w ^ (-tau))) := by
      have hint1 : IntegrableOn
          (fun w => Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau)) -
            (q - 1) / (2 * q) * t_c *
              (w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) * ((tau - 1) * w ^ (-tau))))
          (Set.Ioi 1) := hint_log.sub (hint_F0.const_mul _)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub hint_log (hint_F0.const_mul _),
        ← integral_sub hint1 (hint_mean.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi (fun w _ => ?_)
      unfold h4ED5; ring
    have hzero : ∫ w in Set.Ioi (1 : ℝ), ((tau - 1) * (h4ED5 q (t_c * w) * w ^ (-tau))) = 0 := by
      rw [hcomb]
      set A : ℝ := ∫ w in Set.Ioi (1 : ℝ), Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))
      set B : ℝ := ∫ w in Set.Ioi (1 : ℝ), w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) * ((tau - 1) * w ^ (-tau))
      set M : ℝ := (tau - 1) / (tau - 2)
      have hK' : A / M - (q - 1) / (2 * q) * t_c * (B / M) - t_c / q = 0 := by
        have hK1 : (∫ w in Set.Ici (1 : ℝ), Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))) / M -
            (q - 1) / (2 * q) * t_c *
              ((∫ w in Set.Ici (1 : ℝ), w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) *
                ((tau - 1) * w ^ (-tau))) / M) - t_c / q = 0 := by
          change (∫ w in Set.Ici (1 : ℝ), Real.log ((Real.exp (t_c * w) + q - 1) / q) * ((tau - 1) * w ^ (-tau))) /
                (∫ w in Set.Ici (1 : ℝ), w * ((tau - 1) * w ^ (-tau))) -
              (q - 1) / (2 * q) * t_c *
                ((∫ w in Set.Ici (1 : ℝ), w * ((Real.exp (t_c * w) - 1) / (Real.exp (t_c * w) + q - 1)) *
                  ((tau - 1) * w ^ (-tau))) / (∫ w in Set.Ici (1 : ℝ), w * ((tau - 1) * w ^ (-tau)))) -
              t_c / q = 0 at hK
          rwa [hmean] at hK
        simpa only [integral_Ici_eq_integral_Ioi, A, B] using hK1
      have hmean' : ∫ w in Set.Ioi (1 : ℝ), w * ((tau - 1) * w ^ (-tau)) = M := by
        rw [← integral_Ici_eq_integral_Ioi]; exact hmean
      rw [hmean']
      have hm0 : M ≠ 0 := ne_of_gt hmean_pos
      calc A - (q - 1) / (2 * q) * t_c * B - t_c / q * M
          = (A / M - (q - 1) / (2 * q) * t_c * (B / M) - t_c / q) * M := by
              field_simp [hm0]
        _ = 0 * M := by rw [hK']
        _ = 0 := zero_mul M
    rw [integral_const_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
  -- Scale w -> x = t_c * w
  have hscale : ∫ w in Set.Ioi (1 : ℝ), h4ED5 q (t_c * w) * w ^ (-tau) =
      t_c ^ (tau - 1) * ∫ x in Set.Ioi t_c, h4ED5 q x * x ^ (-tau) := by
    have hcongr : ∫ w in Set.Ioi (1 : ℝ), h4ED5 q (t_c * w) * w ^ (-tau) =
        t_c ^ tau * ∫ w in Set.Ioi (1 : ℝ), h4ED5 q (t_c * w) * (t_c * w) ^ (-tau) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
      have hw0 : 0 < w := lt_trans zero_lt_one hw
      rw [Real.mul_rpow (le_of_lt ht_c) (le_of_lt hw0)]
      have hc : t_c ^ tau * t_c ^ (-tau) = 1 := by
        rw [← Real.rpow_add ht_c, add_neg_cancel, Real.rpow_zero]
      calc h4ED5 q (t_c * w) * w ^ (-tau)
          = (t_c ^ tau * t_c ^ (-tau)) * (h4ED5 q (t_c * w) * w ^ (-tau)) := by rw [hc, one_mul]
        _ = t_c ^ tau * (h4ED5 q (t_c * w) * (t_c ^ (-tau) * w ^ (-tau))) := by ring
    rw [hcongr]
    have hmul := integral_comp_mul_left_Ioi (fun x => h4ED5 q x * x ^ (-tau)) (1 : ℝ) ht_c
    simp only [mul_one, smul_eq_mul] at hmul
    rw [hmul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one t_c, ← Real.rpow_add ht_c, sub_eq_add_neg]
  have hneg := integral_Ioi_h4ED5_neg htau hq ht_c htle
  have hpos : 0 < t_c ^ (tau - 1) := Real.rpow_pos_of_pos ht_c _
  have hlt0 : ∫ w in Set.Ioi (1 : ℝ), h4ED5 q (t_c * w) * w ^ (-tau) < 0 := by
    rw [hscale]
    exact mul_neg_of_pos_of_neg hpos hneg
  linarith
