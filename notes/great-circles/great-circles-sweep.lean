import Mathlib

namespace OMA.S_opg_3_colourability_of_arrangements_of_great_circles

/-- `x` lies on the great circle with normal `v`. -/
def OnCircle (v x : EuclideanSpace ℝ (Fin 3)) : Prop := ‖x‖ = 1 ∧ inner ℝ v x = 0

/-- `x` is an intersection point of two of the circles. -/
def IsVertex {k : ℕ} (n : Fin k → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∃ i j, i ≠ j ∧ OnCircle (n i) x ∧ OnCircle (n j) x

/-- `p` and `q` are joined by an arc of the arrangement: consecutive intersection points on a
common circle. -/
def IsArc {k : ℕ} (n : Fin k → EuclideanSpace ℝ (Fin 3)) (p q : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  p ≠ q ∧ q ≠ -p ∧ ∃ i, OnCircle (n i) p ∧ OnCircle (n i) q ∧
    ∀ r, IsVertex n r → OnCircle (n i) r → ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ r = a • p + b • q

/-- **3-colourability of arrangements of great circles (Felsner, Hurtado, Noy, Streinu).**
The arrangement graph of `k ≥ 3` great circles, no three through a common point, has a proper
colouring with three colours. -/
theorem main : ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 3 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
      ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3, ∀ p q, IsVertex n p → IsVertex n q →
        IsArc n p q → c p ≠ c q := by
  sorry

end OMA.S_opg_3_colourability_of_arrangements_of_great_circles

namespace GreatCircles

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A vector orthogonal to three linearly independent vectors of `ℝ³` is zero. -/
theorem eq_zero_of_orth3 {a b c x : E} (h : LinearIndependent ℝ ![a, b, c])
    (ha : inner ℝ a x = 0) (hb : inner ℝ b x = 0) (hc : inner ℝ c x = 0) : x = 0 := by
  have hspan : Submodule.span ℝ (Set.range ![a, b, c]) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp)
  have key : ∀ y ∈ Submodule.span ℝ (Set.range ![a, b, c]), inner ℝ y x = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i <;> simpa
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul r y _ hy => rw [inner_smul_left, hy, mul_zero]
  have := key x (by rw [hspan]; trivial)
  exact inner_self_eq_zero.mp this

end GreatCircles

open Real

namespace GreatCirclesSweep

/-- On `[-π, π]`, `cos β ≤ cos x` exactly when `|x| ≤ β`, for `β ∈ [0, π]`. -/
theorem cos_le_cos_iff_abs_le {β x : ℝ} (hβ0 : 0 ≤ β) (hβπ : β ≤ π) (hx1 : -π ≤ x)
    (hx2 : x ≤ π) : cos β ≤ cos x ↔ |x| ≤ β := by
  rw [← Real.cos_abs x]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hβ0, hβπ⟩ ⟨abs_nonneg x, abs_le.mpr ⟨hx1, hx2⟩⟩

/-- The cap lemma with `φ = 0` and `b ∈ (-π, π]`. -/
theorem cap_core0 {a b c s : ℝ} (hb1 : -π < b) (hb2 : b ≤ π) (hab : a < b) (hbc : b < c)
    (hcs : c ≤ s) (hsa : s ≤ a + 2 * π) (ha : cos a < cos b) (hc : cos c < cos b) :
    cos s < cos b := by
  by_contra hge
  replace hge := not_lt.mp hge
  set β := |b| with hβ
  have hβ0 : 0 ≤ β := abs_nonneg b
  have hβπ : β ≤ π := abs_le.mpr ⟨hb1.le, hb2⟩
  have hcb : cos b = cos β := (Real.cos_abs b).symm
  have hbβ : -β ≤ b := neg_abs_le b
  have hbβ' : b ≤ β := le_abs_self b
  have hpi := Real.pi_pos
  -- a point `x ∈ [-β, β]` is at least as high as `b`
  have high : ∀ x, -β ≤ x → x ≤ β → cos b ≤ cos x := by
    intro x h1 h2
    rw [hcb]
    exact (cos_le_cos_iff_abs_le hβ0 hβπ (by linarith) (by linarith)).mpr (abs_le.mpr ⟨h1, h2⟩)
  by_cases hsπ : s ≤ π
  · -- `s` is in the same arc `[-β, β]` as `b`, and so is `c ∈ (b, s]`
    have hs : |s| ≤ β := by
      rw [← cos_le_cos_iff_abs_le hβ0 hβπ (by linarith) hsπ, ← hcb]; exact hge
    have := high c (by linarith) (by linarith [(abs_le.mp hs).2])
    linarith
  · -- `s - 2π` is in `[-β, β]`, and so is `a ∈ [s - 2π, b)`
    replace hsπ := lt_of_not_ge hsπ
    have h2 : cos (s - 2 * π) = cos s := by rw [Real.cos_sub_two_pi]
    have hs : |s - 2 * π| ≤ β := by
      rw [← cos_le_cos_iff_abs_le hβ0 hβπ (by linarith) (by linarith), h2, ← hcb]; exact hge
    have := high a (by linarith [(abs_le.mp hs).1]) (by linarith)
    linarith

/-- **Cap lemma.** For the height `cos (θ - φ)` along a circle: if the vertex at angle `b` is
strictly higher than its cyclic neighbours at angles `a < b < c` (`c < a + 2π`), then every
point at an angle `s ∈ [c, a + 2π]`, i.e. outside the open arc `(a, c)`, is strictly lower. -/
theorem cap_lemma {φ a b c s : ℝ} (hab : a < b) (hbc : b < c) (hcs : c ≤ s)
    (hsa : s ≤ a + 2 * π) (ha : cos (a - φ) < cos (b - φ)) (hc : cos (c - φ) < cos (b - φ)) :
    cos (s - φ) < cos (b - φ) := by
  -- shift by a multiple of `2π` so that the vertex lies in `(-π, π]`
  set d := toIocDiv Real.two_pi_pos (-π) (b - φ)
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) (b - φ)
  have hmod : toIocMod Real.two_pi_pos (-π) (b - φ) = b - φ - d • (2 * π) :=
    (self_sub_toIocDiv_zsmul _ _ _).symm
  have key : ∀ x : ℝ, cos (x - φ) = cos (x - φ - d • (2 * π)) := by
    intro x; rw [zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
  rw [key s, key b]
  rw [key a, key b] at ha
  rw [key c, key b] at hc
  rw [hmod] at hmem
  obtain ⟨h1, h2⟩ := hmem
  exact cap_core0 (a := a - φ - d • (2 * π)) (c := c - φ - d • (2 * π)) h1 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) ha hc


open OMA.S_opg_3_colourability_of_arrangements_of_great_circles

theorem polar (a b : ℝ) : ∃ A φ : ℝ, 0 ≤ A ∧ A * cos φ = a ∧ A * sin φ = b :=
  ⟨‖(⟨a, b⟩ : ℂ)‖, Complex.arg ⟨a, b⟩, norm_nonneg _, Complex.norm_mul_cos_arg _,
    Complex.norm_mul_sin_arg _⟩

theorem polar_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, -π < θ ∧ θ ≤ π ∧ cos θ = a ∧ sin θ = b := by
  set z : ℂ := ⟨a, b⟩
  have h2 : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [z]; nlinarith [h]
  have hz : ‖z‖ = 1 := by
    have := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1)]
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg z; rw [hz, one_mul] at this; simpa [z] using this
  · have := Complex.norm_mul_sin_arg z; rw [hz, one_mul] at this; simpa [z] using this

/-- **Each great circle has at most one cap.** In the arrangement's own terms: let `p`, `q`, `r`
be vertices on circle `i`, with `q` and `r` distinct arc-neighbours of `p` on that circle (no
vertex of circle `i` strictly inside the shorter arc `a p + b q`, `a, b > 0`, and likewise for
`r`). If both neighbours are strictly lower than `p` for the height `⟪N, ·⟫`, then every other
vertex of circle `i` is strictly lower than `p`. -/
theorem cap_is_highest {k : ℕ} (n : Fin k → GreatCircles.E) (i : Fin k) (hni : n i ≠ 0)
    (N : GreatCircles.E) {p q r : GreatCircles.E}
    (hp : OnCircle (n i) p) (hq : OnCircle (n i) q) (hr : OnCircle (n i) r)
    (hqv : IsVertex n q) (hrv : IsVertex n r)
    (hpq : q ≠ p ∧ q ≠ -p) (hpr : r ≠ p ∧ r ≠ -p) (hqr : q ≠ r)
    (harc_q : ∀ s, IsVertex n s → OnCircle (n i) s →
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ s = a • p + b • q)
    (harc_r : ∀ s, IsVertex n s → OnCircle (n i) s →
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ s = a • p + b • r)
    (hq_low : inner ℝ N q < inner ℝ N p) (hr_low : inner ℝ N r < inner ℝ N p) :
    ∀ s, IsVertex n s → OnCircle (n i) s → s ≠ p → inner ℝ N s < inner ℝ N p := by
  obtain ⟨hp1, hpu⟩ := hp
  have hpi := Real.pi_pos
  -- an orthonormal frame `p, e` of the plane of circle `i`
  set c := inner ℝ q p
  set v := q - c • p with hvdef
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp1]; norm_num
  have hvp : inner ℝ v p = 0 := by
    simp only [v, inner_sub_left, real_inner_smul_left, hpp, c]; ring
  have hvu : inner ℝ (n i) v = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, hq.2, hpu]; ring
  have hv0 : v ≠ 0 := by
    intro h0
    have hqc : q = c • p := sub_eq_zero.mp h0
    have habs : |c| = 1 := by
      have := congrArg norm hqc
      rwa [norm_smul, hp1, hq.1, mul_one, Real.norm_eq_abs, eq_comm] at this
    rcases abs_eq zero_le_one |>.mp habs with h1 | h1
    · exact hpq.1 (by rw [hqc, h1, one_smul])
    · exact hpq.2 (by rw [hqc, h1, neg_one_smul])
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set e := ‖v‖⁻¹ • v with hedef
  have he1 : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have hep : inner ℝ e p = 0 := by rw [hedef, real_inner_smul_left, hvp, mul_zero]
  have hpe : inner ℝ p e = 0 := by rw [real_inner_comm]; exact hep
  have heu : inner ℝ (n i) e = 0 := by rw [hedef, real_inner_smul_right, hvu, mul_zero]
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have hqe : inner ℝ q e = ‖v‖ := by
    have hqv' : inner ℝ q v = ‖v‖ ^ 2 := by
      have hq' : q = v + c • p := by rw [hvdef]; abel
      have : inner ℝ (v + c • p) v = ‖v‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_comm v p, hvp, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
      rw [← hq'] at this; exact this
    rw [hedef, real_inner_smul_right, hqv']; field_simp
  clear_value e
  have hind : LinearIndependent ℝ ![p, e, n i] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro j
      fin_cases j
      · show p ≠ 0; intro h; rw [h, norm_zero] at hp1; norm_num at hp1
      · show e ≠ 0; intro h; rw [h, norm_zero] at he1; norm_num at he1
      · show n i ≠ 0; exact hni
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
        first | assumption | (rw [real_inner_comm]; assumption)
  -- every point of circle `i` is `cos θ • p + sin θ • e`
  have angle : ∀ x, OnCircle (n i) x →
      ∃ θ, -π < θ ∧ θ ≤ π ∧ x = cos θ • p + sin θ • e := by
    intro x hx
    set a := inner ℝ x p
    set b := inner ℝ x e
    have hx' : x = a • p + b • e := by
      have h0 := GreatCircles.eq_zero_of_orth3 hind (x := x - a • p - b • e)
        (by simp only [inner_sub_right, real_inner_smul_right, hpp, hpe, a, real_inner_comm p x]; ring)
        (by simp only [inner_sub_right, real_inner_smul_right, hee, hep, b, real_inner_comm e x]; ring)
        (by simp only [inner_sub_right, real_inner_smul_right, hx.2, hpu, heu]; ring)
      rw [sub_sub, sub_eq_zero] at h0; exact h0
    have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx.1]; norm_num
    rw [hx'] at hxx
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpp,
      hee, hpe, hep] at hxx
    obtain ⟨θ, h1, h2, hc, hs⟩ := polar_unit (a := a) (b := b) (by linear_combination hxx)
    exact ⟨θ, h1, h2, by rw [hc, hs]; exact hx'⟩
  -- heights along the circle
  obtain ⟨A, φ, hA0, hAc, hAs⟩ := polar (inner ℝ N p) (inner ℝ N e)
  have height : ∀ θ, inner ℝ N (cos θ • p + sin θ • e) = A * cos (θ - φ) := by
    intro θ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hAc, ← hAs, Real.cos_sub]
    ring
  have hph : inner ℝ N p = A * cos (0 - φ) := by rw [zero_sub, Real.cos_neg, hAc]
  -- points strictly inside an arc from `p`
  have arc : ∀ γ θ, sin γ ≠ 0 → 0 < sin (γ - θ) / sin γ → 0 < sin θ / sin γ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        cos θ • p + sin θ • e = a • p + b • (cos γ • p + sin γ • e) := by
    intro γ θ hγ ha hb
    refine ⟨_, _, ha, hb, ?_⟩
    have h1 : sin (γ - θ) / sin γ + sin θ / sin γ * cos γ = cos θ := by
      rw [Real.sin_sub]; field_simp; ring
    have h2 : sin θ / sin γ * sin γ = sin θ := by field_simp
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, h1, h2]
  have pos_case : ∀ γ θ, 0 < θ → θ < γ → γ < π →
      sin γ ≠ 0 ∧ 0 < sin (γ - θ) / sin γ ∧ 0 < sin θ / sin γ := by
    intro γ θ h1 h2 h3
    have sγ := Real.sin_pos_of_pos_of_lt_pi (by linarith) h3
    refine ⟨sγ.ne', div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) sγ,
      div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)) sγ⟩
  have neg_case : ∀ γ θ, -π < γ → γ < θ → θ < 0 →
      sin γ ≠ 0 ∧ 0 < sin (γ - θ) / sin γ ∧ 0 < sin θ / sin γ := by
    intro γ θ h1 h2 h3
    have sγ := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h1
    refine ⟨sγ.ne, div_pos_of_neg_of_neg
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) sγ,
      div_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h3 (by linarith)) sγ⟩
  -- the angle of `q` is in `(0, π)`
  obtain ⟨βq, hq1, hq2, hqeq⟩ := angle q hq
  have hsq : sin βq = ‖v‖ := by
    rw [← hqe, hqeq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpe, hee]; ring
  have hβq0 : 0 < βq := by
    by_contra h; push Not at h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h hq1.le
    linarith
  have hβqπ : βq < π := by
    rcases hq2.lt_or_eq with h | h
    · exact h
    · rw [h, Real.sin_pi] at hsq; linarith
  -- the angle of `r` is in `(-π, 0)`
  obtain ⟨βr, hr1, hr2, hreq⟩ := angle r hr
  have hβr0 : βr ≠ 0 := by
    intro h; apply hpr.1; rw [hreq, h, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hβrπ : βr ≠ π := by
    intro h; apply hpr.2
    rw [hreq, h, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]
  have hβrneg : βr < 0 := by
    by_contra h; push Not at h
    have hpos : 0 < βr := lt_of_le_of_ne h (Ne.symm hβr0)
    have hlt : βr < π := lt_of_le_of_ne hr2 hβrπ
    rcases lt_trichotomy βr βq with h1 | h1 | h1
    · obtain ⟨h3, ha, hb⟩ := pos_case βq βr hpos h1 hβqπ
      exact harc_q r hrv hr (by rw [hreq, hqeq]; exact arc βq βr h3 ha hb)
    · exact hqr (by rw [hqeq, hreq, h1])
    · obtain ⟨h3, ha, hb⟩ := pos_case βr βq hβq0 h1 hlt
      exact harc_r q hqv hq (by rw [hreq, hqeq]; exact arc βr βq h3 ha hb)
  -- the height amplitude is positive, and the neighbours give the cap inequalities
  have hqh : A * cos (βq - φ) < A * cos (0 - φ) := by
    rw [← height, ← hqeq, ← hph]; exact hq_low
  have hrh : A * cos (βr - φ) < A * cos (0 - φ) := by
    rw [← height, ← hreq, ← hph]; exact hr_low
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hqh; simp at hqh
  have cq := lt_of_mul_lt_mul_left hqh hA0
  have cr := lt_of_mul_lt_mul_left hrh hA0
  -- any other vertex of the circle
  intro s hsv hs hsp
  obtain ⟨σ, hs1, hs2, hseq⟩ := angle s hs
  have hσ0 : σ ≠ 0 := by
    intro h; apply hsp; rw [hseq, h, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  rw [hseq, height, hph]
  apply mul_lt_mul_of_pos_left _ hApos
  rcases lt_or_gt_of_ne hσ0 with hneg | hpos
  · -- `σ < 0`: not inside the arc to `r`, so `σ ≤ βr`; use `σ + 2π`
    have hle : σ ≤ βr := by
      by_contra h; push Not at h
      obtain ⟨h3, ha, hb⟩ := neg_case βr σ hr1 h hneg
      exact harc_r s hsv hs (by rw [hseq, hreq]; exact arc βr σ h3 ha hb)
    have := cap_lemma (φ := φ) (a := βr) (b := 0) (c := βq) (s := σ + 2 * π) hβrneg hβq0
      (by linarith) (by linarith) cr cq
    rwa [show σ + 2 * π - φ = (σ - φ) + 2 * π by ring, Real.cos_add_two_pi] at this
  · -- `σ > 0`: not inside the arc to `q`, so `σ ≥ βq`
    have hge : βq ≤ σ := by
      by_contra h; push Not at h
      obtain ⟨h3, ha, hb⟩ := pos_case βq σ hpos h hβqπ
      exact harc_q s hsv hs (by rw [hseq, hqeq]; exact arc βq σ h3 ha hb)
    exact cap_lemma (φ := φ) (a := βr) (b := 0) (c := βq) (s := σ) hβrneg hβq0 hge
      (by linarith) cr cq

end GreatCirclesSweep

