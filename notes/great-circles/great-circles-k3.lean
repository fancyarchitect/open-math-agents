open OMA.S_opg_3_colourability_of_arrangements_of_great_circles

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

/-- Two unit vectors on two common circles, with a third independent normal, are equal or
antipodal. -/
theorem eq_or_eq_neg {a b c p q : E} (h : LinearIndependent ℝ ![a, b, c])
    (hp : OnCircle a p ∧ OnCircle b p) (hq : OnCircle a q ∧ OnCircle b q) :
    q = p ∨ q = -p := by
  obtain ⟨⟨hp1, hpa⟩, ⟨-, hpb⟩⟩ := hp
  obtain ⟨⟨hq1, hqa⟩, ⟨-, hqb⟩⟩ := hq
  set α := inner ℝ c p
  set β := inner ℝ c q
  have hα : α ≠ 0 := by
    intro h0
    have := eq_zero_of_orth3 h hpa hpb h0
    simp [this] at hp1
  have hx : β • p - α • q = 0 := by
    apply eq_zero_of_orth3 h <;>
      simp only [inner_sub_right, inner_smul_right, hpa, hpb, hqa, hqb, α, β] <;> ring
  have hq' : q = (β / α) • p := by
    rw [sub_eq_zero] at hx
    rw [div_eq_inv_mul, mul_smul, hx, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hn : |β / α| = 1 := by
    have := congrArg norm hq'
    rwa [norm_smul, hp1, hq1, mul_one, Real.norm_eq_abs, eq_comm] at this
  rcases abs_eq (zero_le_one) |>.mp hn with h1 | h1
  · left; rw [hq', h1, one_smul]
  · right; rw [hq', h1, neg_one_smul]

/-- With three circles, the colour of a point is the first circle it is not on. -/
noncomputable def col3 (n : Fin 3 → E) (x : E) : Fin 3 := by
  classical
  exact if ¬ OnCircle (n 0) x then 0 else if ¬ OnCircle (n 1) x then 1 else 2

theorem two_others (l : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ l ∧ b ≠ l := by
  fin_cases l <;> decide

/-- **The conjecture for three great circles** (the arrangement graph is an octahedron). -/
theorem main_three (n : Fin 3 → E)
    (hind : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ c : E → Fin 3, ∀ p q, IsVertex n p → IsVertex n q → IsArc n p q → c p ≠ c q := by
  classical
  -- no point lies on all three circles
  have not3 : ∀ x, ‖x‖ = 1 → ¬ (OnCircle (n 0) x ∧ OnCircle (n 1) x ∧ OnCircle (n 2) x) := by
    rintro x hx ⟨h0, h1, h2⟩
    have := eq_zero_of_orth3 (hind 0 1 2 (by decide) (by decide) (by decide)) h0.2 h1.2 h2.2
    simp [this] at hx
  -- a vertex is on the two circles other than its colour
  have others : ∀ x, IsVertex n x → ∀ l, col3 n x = l → ¬ OnCircle (n l) x ∧
      ∀ m, m ≠ l → OnCircle (n m) x := by
    intro x ⟨i, j, hij, hi, hj⟩ l hl
    have h3 := not3 x hi.1
    have hnl : ¬ OnCircle (n l) x := by
      subst hl; unfold col3; split_ifs with h0 h1 <;> simp_all
    refine ⟨hnl, fun m hm => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp_all
  refine ⟨col3 n, fun p q hp hq hpq hc => ?_⟩
  obtain ⟨hne, hneg, -⟩ := hpq
  obtain ⟨-, hpo⟩ := others p hp (col3 n p) rfl
  obtain ⟨-, hqo⟩ := others q hq (col3 n p) hc.symm
  -- the two circles other than the common colour
  obtain ⟨a, b, hab, hal, hbl⟩ := two_others (col3 n p)
  rcases eq_or_eq_neg (hind a b (col3 n p) hab hal hbl) ⟨hpo a hal, hpo b hbl⟩ ⟨hqo a hal, hqo b hbl⟩
    with h | h
  · exact hne h.symm
  · exact hneg h

end GreatCircles
