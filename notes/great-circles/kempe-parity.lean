import Mathlib

/-!
# Kempe changes and the Alon–Tarsi sign of a 3-colouring

Setting: a finite digraph with arcs `e : A`, tail `tl e` and head `hd e`, in which every vertex
has outdegree 2 and indegree 2 (an Eulerian orientation of a 4-regular graph). For a proper
colouring `c : V → ZMod 3` let `stepv` be the `±1` lift of the colour change along an arc and
`S c = ∑ₑ step`. The Alon–Tarsi weight of `c` is `(-1)^(S c / 6)` (`S c` is a multiple of 6).

Theorem `kempe_parity`: swapping two colours `a, b` on a Kempe set `K` (all vertices of `K`
coloured `a` or `b`, closed under `a/b`-coloured neighbours) changes `S` by `6 m` with
`m ≡ #(arcs inside K) (mod 2)`. So a Kempe change flips the weight iff the set has an odd
number of inner arcs.
-/

open Finset

namespace KempeParity

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]

/-- The `±1` lift of the colour change `x → y`. -/
def stepv (x y : ZMod 3) : ℤ := if y - x = 1 then 1 else -1

/-- Exchange the colours `a` and `b`. -/
def sw (a b x : ZMod 3) : ZMod 3 := if x = a then b else a

/-- The total step `S c` of a colouring along all arcs. -/
def S (tl hd : A → V) (c : V → ZMod 3) : ℤ := ∑ e, stepv (c (tl e)) (c (hd e))

/-- Swap the colours `a, b` on the vertices of `K`. -/
def kempeSwap (c : V → ZMod 3) (K : Finset V) (a b : ZMod 3) : V → ZMod 3 :=
  fun v => if v ∈ K then sw a b (c v) else c v

/-! ## Finite checks in `ZMod 3` -/

theorem stepv_cast : ∀ x y : ZMod 3, x ≠ y → ((stepv x y : ℤ) : ZMod 3) = y - x := by
  unfold stepv; decide

theorem stepv_cast_two : ∀ x y : ZMod 3, ((stepv x y : ℤ) : ZMod 2) = 1 := by
  unfold stepv; decide

theorem swap_inner : ∀ a b x y : ZMod 3, a ≠ b → (x = a ∨ x = b) → (y = a ∨ y = b) → x ≠ y →
    stepv (sw a b x) (sw a b y) = - stepv x y ∧ sw a b x ≠ sw a b y := by
  unfold stepv sw; decide

theorem swap_tail : ∀ a b x y : ZMod 3, a ≠ b → (x = a ∨ x = b) → y ≠ a → y ≠ b →
    stepv (sw a b x) y = - stepv x y ∧ sw a b x ≠ y := by
  unfold stepv sw; decide

theorem swap_head : ∀ a b x y : ZMod 3, a ≠ b → (y = a ∨ y = b) → x ≠ a → x ≠ b →
    stepv x (sw a b y) = - stepv x y ∧ x ≠ sw a b y := by
  unfold stepv sw; decide

/-! ## Counting -/

/-- Fibres of size 2 give `∑ₑ g (f e) = ∑ᵥ 2 g v`. -/
theorem sum_comp_two {M : Type*} [AddCommMonoid M] (f : A → V)
    (hf : ∀ v, (univ.filter fun e => f e = v).card = 2) (g : V → M) :
    ∑ e, g (f e) = ∑ v, 2 • g v := by
  rw [← Finset.sum_fiberwise univ f (fun e => g (f e))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun e he => by rw [(mem_filter.1 he).2]), sum_const, hf v]

/-- Fibres of size 2 give `#{e | f e ∈ K} = 2 |K|`. -/
theorem card_mem_two (f : A → V) (hf : ∀ v, (univ.filter fun e => f e = v).card = 2)
    (K : Finset V) : (univ.filter fun e => f e ∈ K).card = 2 * K.card := by
  have h := sum_comp_two f hf (fun v => if v ∈ K then (1 : ℕ) else 0)
  rw [Finset.card_filter, h, ← Finset.smul_sum, Finset.sum_boole, smul_eq_mul,
    show (univ.filter fun v => v ∈ K) = K by ext v; simp, Nat.cast_id]

/-- For a proper colouring, `S c` is a multiple of 3. -/
theorem three_dvd_S (tl hd : A → V) (hout : ∀ v, (univ.filter fun e => tl e = v).card = 2)
    (hin : ∀ v, (univ.filter fun e => hd e = v).card = 2) (c : V → ZMod 3)
    (hc : ∀ e, c (tl e) ≠ c (hd e)) : (3 : ℤ) ∣ S tl hd c := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (S tl hd c) 3)
  push_cast at h
  apply h.mp
  simp only [S, Int.cast_sum]
  rw [Finset.sum_congr rfl (fun e _ => stepv_cast _ _ (hc e)), Finset.sum_sub_distrib,
    sum_comp_two hd hin (fun v => c v), sum_comp_two tl hout (fun v => c v), sub_self]

/-! ## The Kempe parity theorem -/

theorem kempe_parity [DecidableEq A] (tl hd : A → V) (hout : ∀ v, (univ.filter fun e => tl e = v).card = 2)
    (hin : ∀ v, (univ.filter fun e => hd e = v).card = 2) (c : V → ZMod 3)
    (hc : ∀ e, c (tl e) ≠ c (hd e)) (K : Finset V) (a b : ZMod 3) (hab : a ≠ b)
    (hK : ∀ v ∈ K, c v = a ∨ c v = b)
    (hcl_hd : ∀ e, tl e ∈ K → (c (hd e) = a ∨ c (hd e) = b) → hd e ∈ K)
    (hcl_tl : ∀ e, hd e ∈ K → (c (tl e) = a ∨ c (tl e) = b) → tl e ∈ K) :
    ∃ m : ℤ, S tl hd c - S tl hd (kempeSwap c K a b) = 6 * m ∧
      Even (m - ((univ.filter fun e => tl e ∈ K ∧ hd e ∈ K).card : ℤ)) := by
  set c' := kempeSwap c K a b with hc'
  -- arc by arc: the step is negated on arcs touching `K`, unchanged elsewhere; `c'` is proper
  have arc : ∀ e, (stepv (c' (tl e)) (c' (hd e)) =
      if tl e ∈ K ∨ hd e ∈ K then - stepv (c (tl e)) (c (hd e)) else stepv (c (tl e)) (c (hd e)))
      ∧ c' (tl e) ≠ c' (hd e) := by
    intro e
    by_cases ht : tl e ∈ K <;> by_cases hh : hd e ∈ K
    · have := swap_inner a b _ _ hab (hK _ ht) (hK _ hh) (hc e)
      simpa [hc', kempeSwap, ht, hh] using this
    · have hy : ¬ (c (hd e) = a ∨ c (hd e) = b) := fun h => hh (hcl_hd e ht h)
      push Not at hy
      have := swap_tail a b _ _ hab (hK _ ht) hy.1 hy.2
      simpa [hc', kempeSwap, ht, hh] using this
    · have hx : ¬ (c (tl e) = a ∨ c (tl e) = b) := fun h => ht (hcl_tl e hh h)
      push Not at hx
      have := swap_head a b _ _ hab (hK _ hh) hx.1 hx.2
      simpa [hc', kempeSwap, ht, hh] using this
    · simpa [hc', kempeSwap, ht, hh] using hc e
  -- the difference of the two sums is twice the sum `T` over arcs touching `K`
  set T := ∑ e ∈ univ.filter (fun e => tl e ∈ K ∨ hd e ∈ K), stepv (c (tl e)) (c (hd e)) with hT
  have hdiff : S tl hd c - S tl hd c' = 2 * T := by
    simp only [S, ← Finset.sum_sub_distrib, hT, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(arc e).1]
    split_ifs <;> ring
  -- divisibility by 3
  have h3 : (3 : ℤ) ∣ T := by
    have d1 := three_dvd_S tl hd hout hin c hc
    have d2 := three_dvd_S tl hd hout hin c' (fun e => (arc e).2)
    have : (3 : ℤ) ∣ 2 * T := hdiff ▸ dvd_sub d1 d2
    omega
  -- parity of `T`: it has the parity of the number of arcs touching `K`
  have h2 : (2 : ℤ) ∣ T - ((univ.filter fun e => tl e ∈ K ∨ hd e ∈ K).card : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    rw [hT]; push_cast
    rw [Finset.sum_congr rfl (fun e _ => stepv_cast_two _ _), sum_const, nsmul_eq_mul, mul_one,
      sub_self]
  -- arcs touching `K` plus arcs inside `K` = 4 |K|
  have hcount : ((univ.filter fun e => tl e ∈ K ∨ hd e ∈ K).card : ℤ) +
      ((univ.filter fun e => tl e ∈ K ∧ hd e ∈ K).card : ℤ) = 4 * K.card := by
    have := Finset.card_union_add_card_inter (univ.filter fun e => tl e ∈ K)
      (univ.filter fun e => hd e ∈ K)
    rw [← Finset.filter_or, ← Finset.filter_and, card_mem_two tl hout K,
      card_mem_two hd hin K] at this
    omega
  obtain ⟨m, hm⟩ := h3
  refine ⟨m, by rw [hdiff, hm]; ring, ?_⟩
  rw [even_iff_two_dvd]
  omega

end KempeParity
