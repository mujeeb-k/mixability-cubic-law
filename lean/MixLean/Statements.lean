import Mathlib

/-!
# Statements for the δ³ law

Lean 4 / Mathlib statements of the main results of the paper "Minimum variance near complete mixability:
a sharp cubic law for a mixture of two uniforms". The lower bound (Proposition 2.6 of the paper) is proved
as `main_lower_exact`, using only Lean's standard axioms. The two combinatorial facts about the
permutation `PI` used by the plateau pairing are proved by `decide`.

The upper bound of the paper (Section 3) is proved there analytically and is not formalized here.

Correspondence with the paper:
* `limit_ineq`, `dual_pointwise`, `dual_integral`, `weak_duality`, `main_lower_exact` : Section 2
* `PI_perm`, `PI_displacements` : the permutation in the proof of Lemma 3.1
-/

open MeasureTheory Set

noncomputable section

namespace MixLean

/-- The law `G δ = (1/3)·Unif[0,1] + (2/3)·Unif[δ, 1/2 - δ]`, as a measure on `ℝ`. -/
def G (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 3) • volume.restrict (Icc (0 : ℝ) 1) +
    ENNReal.ofReal ((2 / 3) / (1 / 2 - 2 * δ)) • volume.restrict (Icc δ (1 / 2 - δ))

/-- `μ` is a coupling of three copies of `G δ` on `ℝ × ℝ × ℝ`. -/
def IsCoupling (δ : ℝ) (μ : Measure (ℝ × ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map (fun p => p.1) = G δ ∧
    μ.map (fun p => p.2.1) = G δ ∧ μ.map (fun p => p.2.2) = G δ

/-- The cost `(x₁ + x₂ + x₃ - 1)²`; its expectation is the variance of the sum, since the mean sum is 1. -/
def cost (p : ℝ × ℝ × ℝ) : ℝ := (p.1 + p.2.1 + p.2.2 - 1) ^ 2

/-- `V δ`: the least achievable variance of the sum. -/
def V (δ : ℝ) : ℝ := sInf {c | ∃ μ, IsCoupling δ μ ∧ c = ∫ p, cost p ∂μ}

/-! ## The dual certificate -/

/-- Potential for a large entry `1 - δλ`. -/
def α (l : ℝ) : ℝ := if l ≤ 2 then 12 - 12 * l / 5 else if l ≤ 8 then (8 - l) ^ 2 / 5 else 0

/-- Potential for a small entry `δσ`. -/
def β (s : ℝ) : ℝ := if s ≤ 8 / 5 then 168 / 25 - 12 * s / 5 else if s ≤ 4 then (4 - s) ^ 2 / 2 else 0

/-- The dual function `φ_δ`: `δ²α` near 1, `-δ²β` near 0, zero in between (including near `1/2 - δ`). -/
def φ (δ x : ℝ) : ℝ :=
  if 1 - 8 * δ ≤ x then δ ^ 2 * α ((1 - x) / δ) else if x ≤ 4 * δ then -(δ ^ 2 * β (x / δ)) else 0

/-! ### Helper lemmas for the dual certificate -/

lemma β_nonneg (s : ℝ) : 0 ≤ β s := by
  unfold β; split_ifs <;> nlinarith [sq_nonneg (4 - s)]

lemma β_conv (s t : ℝ) : 2 * β ((s + t) / 2) ≤ β s + β t := by
  unfold β
  split_ifs <;> nlinarith [sq_nonneg (s - t), sq_nonneg (s - 8/5), sq_nonneg (t - 8/5), sq_nonneg (s - 4),
    sq_nonneg (t - 4), sq_nonneg (s + t - 16/5), sq_nonneg (s + t - 8)]

lemma F_bound (l u : ℝ) : α l ≤ (u - l) ^ 2 + 2 * β (u / 2) := by
  unfold α β
  split_ifs <;>
    nlinarith [sq_nonneg (u - l - 6/5), sq_nonneg (u / 2 - 8/5), sq_nonneg (5 * u - 4 * l - 8), sq_nonneg (l - 2),
      sq_nonneg (u - l), sq_nonneg (8 - l), sq_nonneg (4 - u / 2)]

/-- The limit-model inequality. -/
theorem limit_ineq (l s₁ s₂ : ℝ) (hl : 0 ≤ l) (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) :
    α l - β s₁ - β s₂ ≤ (s₁ + s₂ - l) ^ 2 := by
  have h1 := β_conv s₁ s₂
  have h2 := F_bound l (s₁ + s₂)
  linarith

lemma α_le_12 (l : ℝ) (hl : 0 ≤ l) : α l ≤ 12 := by
  unfold α; split_ifs <;> nlinarith

lemma α_le_sq (l : ℝ) (hl : 0 ≤ l) (h8 : l ≤ 8) : α l ≤ (8 - l) ^ 2 / 5 := by
  unfold α; split_ifs <;> nlinarith [sq_nonneg (l - 2)]

lemma φ_high {δ x : ℝ} (hx : 1 - 8 * δ ≤ x) : φ δ x = δ ^ 2 * α ((1 - x) / δ) := by
  unfold φ; simp only [hx, ↓reduceIte]

lemma φ_low {δ x : ℝ} (hδ : 0 < δ) (hx : ¬ (1 - 8 * δ ≤ x)) : φ δ x = -(δ ^ 2 * β (x / δ)) := by
  unfold φ; simp only [hx, ↓reduceIte]
  split_ifs with h
  · rfl
  · have h4 : 4 < x / δ := by rw [lt_div_iff₀ hδ]; linarith
    have : β (x / δ) = 0 := by
      unfold β; rw [ite_cond_eq_false _ _ (eq_false (by linarith)), ite_cond_eq_false _ _ (eq_false (by linarith))]
    rw [this]; ring

lemma one_high {δ x₁ x₂ x₃ : ℝ} (hδ : 0 < δ) (h1 : x₁ ∈ Icc (0:ℝ) 1) (h2 : x₂ ∈ Icc (0:ℝ) 1)
    (h3 : x₃ ∈ Icc (0:ℝ) 1) (H1 : 1 - 8 * δ ≤ x₁) (H2 : ¬ (1 - 8 * δ ≤ x₂)) (H3 : ¬ (1 - 8 * δ ≤ x₃)) :
    φ δ x₁ + φ δ x₂ + φ δ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2 := by
  rw [φ_high H1, φ_low hδ H2, φ_low hδ H3]
  have hl : 0 ≤ (1 - x₁) / δ := div_nonneg (by linarith [h1.2]) hδ.le
  have hs : 0 ≤ x₂ / δ := div_nonneg h2.1 hδ.le
  have ht : 0 ≤ x₃ / δ := div_nonneg h3.1 hδ.le
  have L := limit_ineq _ _ _ hl hs ht
  have key : δ * (x₂ / δ + x₃ / δ - (1 - x₁) / δ) = x₁ + x₂ + x₃ - 1 := by
    field_simp; ring
  have hd2 : 0 < δ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left L hd2.le
  calc δ ^ 2 * α ((1 - x₁) / δ) + -(δ ^ 2 * β (x₂ / δ)) + -(δ ^ 2 * β (x₃ / δ))
      = δ ^ 2 * (α ((1 - x₁) / δ) - β (x₂ / δ) - β (x₃ / δ)) := by ring
    _ ≤ δ ^ 2 * (x₂ / δ + x₃ / δ - (1 - x₁) / δ) ^ 2 := this
    _ = (x₁ + x₂ + x₃ - 1) ^ 2 := by rw [← key]; ring

lemma high_le_sq {δ x : ℝ} (hδ : 0 < δ) (hx1 : x ≤ 1) (H : 1 - 8 * δ ≤ x) :
    φ δ x ≤ (x - 1 + 8 * δ) ^ 2 / 5 := by
  rw [φ_high H]
  have hl : 0 ≤ (1 - x) / δ := div_nonneg (by linarith) hδ.le
  have h8 : (1 - x) / δ ≤ 8 := by rw [div_le_iff₀ hδ]; linarith
  have A := α_le_sq _ hl h8
  have e : δ ^ 2 * ((8 - (1 - x) / δ) ^ 2 / 5) = (x - 1 + 8 * δ) ^ 2 / 5 := by
    field_simp; ring
  calc δ ^ 2 * α ((1 - x) / δ) ≤ δ ^ 2 * ((8 - (1 - x) / δ) ^ 2 / 5) :=
        mul_le_mul_of_nonneg_left A (by positivity)
    _ = (x - 1 + 8 * δ) ^ 2 / 5 := e

lemma high_le_12 {δ x : ℝ} (hδ : 0 < δ) (hx1 : x ≤ 1) (H : 1 - 8 * δ ≤ x) : φ δ x ≤ 12 * δ ^ 2 := by
  rw [φ_high H]
  have hl : 0 ≤ (1 - x) / δ := div_nonneg (by linarith) hδ.le
  nlinarith [α_le_12 _ hl, sq_nonneg δ]

lemma low_nonpos {δ x : ℝ} (hδ : 0 < δ) (H : ¬ (1 - 8 * δ ≤ x)) : φ δ x ≤ 0 := by
  rw [φ_low hδ H]; nlinarith [β_nonneg (x / δ), sq_nonneg δ]

lemma two_high {δ x₁ x₂ x₃ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 22) (h1 : x₁ ∈ Icc (0:ℝ) 1) (h2 : x₂ ∈ Icc (0:ℝ) 1)
    (h3 : x₃ ∈ Icc (0:ℝ) 1) (H1 : 1 - 8 * δ ≤ x₁) (H2 : 1 - 8 * δ ≤ x₂) (H3 : ¬ (1 - 8 * δ ≤ x₃)) :
    φ δ x₁ + φ δ x₂ + φ δ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2 := by
  have a1 := high_le_sq hδ h1.2 H1
  have a2 := high_le_sq hδ h2.2 H2
  have a3 := low_nonpos hδ H3
  have hA : 0 ≤ x₁ - 1 + 8 * δ := by linarith
  have hB : 0 ≤ x₂ - 1 + 8 * δ := by linarith
  have hS : (x₁ - 1 + 8 * δ) + (x₂ - 1 + 8 * δ) ≤ x₁ + x₂ + x₃ - 1 := by linarith [h3.1]
  nlinarith [mul_nonneg hA hB, sq_nonneg (x₁ - 1 + 8 * δ), sq_nonneg (x₂ - 1 + 8 * δ),
    mul_le_mul hS hS (by linarith) (by linarith)]

lemma three_high {δ x₁ x₂ x₃ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 22) (h1 : x₁ ∈ Icc (0:ℝ) 1) (h2 : x₂ ∈ Icc (0:ℝ) 1)
    (h3 : x₃ ∈ Icc (0:ℝ) 1) (H1 : 1 - 8 * δ ≤ x₁) (H2 : 1 - 8 * δ ≤ x₂) (H3 : 1 - 8 * δ ≤ x₃) :
    φ δ x₁ + φ δ x₂ + φ δ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2 := by
  have a1 := high_le_12 hδ h1.2 H1
  have a2 := high_le_12 hδ h2.2 H2
  have a3 := high_le_12 hδ h3.2 H3
  have hS : 20 * δ ≤ x₁ + x₂ + x₃ - 1 := by linarith
  nlinarith [mul_le_mul hS hS (by positivity) (by linarith), sq_nonneg δ]



/-- The pointwise dual inequality on `[0,1]³` (the certificate is feasible). -/
theorem dual_pointwise (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 22) (x₁ x₂ x₃ : ℝ)
    (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hx₃ : x₃ ∈ Icc (0 : ℝ) 1) :
    φ δ x₁ + φ δ x₂ + φ δ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2 := by
  by_cases H1 : 1 - 8 * δ ≤ x₁ <;> by_cases H2 : 1 - 8 * δ ≤ x₂ <;> by_cases H3 : 1 - 8 * δ ≤ x₃
  · exact three_high h0 h1 hx₁ hx₂ hx₃ H1 H2 H3
  · exact two_high h0 h1 hx₁ hx₂ hx₃ H1 H2 H3
  · have := two_high h0 h1 hx₁ hx₃ hx₂ H1 H3 H2
    have e : x₁ + x₃ + x₂ - 1 = x₁ + x₂ + x₃ - 1 := by ring
    rw [e] at this; linarith
  · exact one_high h0 hx₁ hx₂ hx₃ H1 H2 H3
  · have := two_high h0 h1 hx₂ hx₃ hx₁ H2 H3 H1
    have e : x₂ + x₃ + x₁ - 1 = x₁ + x₂ + x₃ - 1 := by ring
    rw [e] at this; linarith
  · have := one_high h0 hx₂ hx₁ hx₃ H2 H1 H3
    have e : x₂ + x₁ + x₃ - 1 = x₁ + x₂ + x₃ - 1 := by ring
    rw [e] at this; linarith
  · have := one_high h0 hx₃ hx₁ hx₂ H3 H1 H2
    have e : x₃ + x₁ + x₂ - 1 = x₁ + x₂ + x₃ - 1 := by ring
    rw [e] at this; linarith
  · have a1 := low_nonpos h0 H1
    have a2 := low_nonpos h0 H2
    have a3 := low_nonpos h0 H3
    nlinarith [sq_nonneg (x₁ + x₂ + x₃ - 1)]


/-! ### Helper lemmas for the exact integral -/

lemma int_quad (a b p q r : ℝ) :
    ∫ x in a..b, (p + q * x + r * x ^ 2) = p * (b - a) + q * (b ^ 2 - a ^ 2) / 2 + r * (b ^ 3 - a ^ 3) / 3 := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun x => p * x + q * x ^ 2 / 2 + r * x ^ 3 / 3)
      (p + q * x + r * x ^ 2) x := by
    intro x _
    have h := (((hasDerivAt_id x).const_mul p).add (((hasDerivAt_pow 2 x).const_mul q).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul r).div_const 3)
    convert h using 1
    · ext y; simp
    · simp; ring
  have hint : IntervalIntegrable (fun x => p + q * x + r * x ^ 2) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => p + q * x + r * x ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- If `f = g` on `(a, b)` and `g` is continuous, `f` is interval integrable with the same integral. -/
lemma piece {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g) (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = ∫ x in a..b, g x := by
  have hE : EqOn g f (uIoo a b) := by
    intro x hx
    simp only [uIoo, inf_of_le_left hab, sup_of_le_right hab] at hx
    exact (h x hx).symm
  exact ⟨(hg.intervalIntegrable a b).congr_uIoo hE,
    intervalIntegral.integral_congr_uIoo (fun x hx => (hE hx).symm)⟩


lemma φ_p1 {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 22) (hx : x ∈ Ioo 0 (8 * δ / 5)) : φ δ x = -(168 * δ ^ 2 / 25) + 12 * δ / 5 * x + 0 * x ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have a1 : ¬ (1 - 8 * δ ≤ x) := not_le.mpr (by linarith)
  have a2 : x ≤ 4 * δ := by linarith
  have a3 : x / δ ≤ 8 / 5 := by rw [div_le_iff₀ hδ]; linarith
  simp only [φ, β, a1, a2, a3, ↓reduceIte]
  field_simp; ring

lemma φ_p2 {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 22) (hx : x ∈ Ioo (8 * δ / 5) (4 * δ)) : φ δ x = -(8 * δ ^ 2) + 4 * δ * x + (-1 / 2) * x ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have a1 : ¬ (1 - 8 * δ ≤ x) := not_le.mpr (by linarith)
  have a2 : x ≤ 4 * δ := by linarith
  have a3 : ¬ (x / δ ≤ 8 / 5) := not_le.mpr (by rw [lt_div_iff₀ hδ]; linarith)
  have a4 : x / δ ≤ 4 := by rw [div_le_iff₀ hδ]; linarith
  simp only [φ, β, a1, a2, a3, a4, ↓reduceIte]
  field_simp; ring

lemma φ_p3 {δ x : ℝ} (hx : x ∈ Ioo (4 * δ) (1 - 8 * δ)) : φ δ x = 0 + 0 * x + 0 * x ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have a1 : ¬ (1 - 8 * δ ≤ x) := not_le.mpr h1
  have a2 : ¬ (x ≤ 4 * δ) := not_le.mpr h0
  simp only [φ, a1, a2, ↓reduceIte]; ring

lemma φ_p4 {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Ioo (1 - 8 * δ) (1 - 2 * δ)) :
    φ δ x = (8 * δ - 1) ^ 2 / 5 + 2 * (8 * δ - 1) / 5 * x + 1 / 5 * x ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have a1 : 1 - 8 * δ ≤ x := h0.le
  have a2 : ¬ ((1 - x) / δ ≤ 2) := not_le.mpr (by rw [lt_div_iff₀ hδ]; linarith)
  have a3 : (1 - x) / δ ≤ 8 := by rw [div_le_iff₀ hδ]; linarith
  simp only [φ, α, a1, a2, a3, ↓reduceIte]
  field_simp; ring

lemma φ_p5 {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Ioo (1 - 2 * δ) 1) :
    φ δ x = (12 * δ ^ 2 - 12 * δ / 5) + 12 * δ / 5 * x + 0 * x ^ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have a1 : 1 - 8 * δ ≤ x := by linarith
  have a2 : (1 - x) / δ ≤ 2 := by rw [div_le_iff₀ hδ]; linarith
  simp only [φ, α, a1, a2, ↓reduceIte]
  field_simp; ring

/-- The exact value of the dual bound. -/
theorem dual_integral (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 22) :
    3 * ∫ x, φ δ x ∂(G δ) = 144 * δ ^ 3 * (5 - 82 * δ) / (125 * (1 - 4 * δ)) := by
  -- pieces of [0,1]
  obtain ⟨i1, e1⟩ := piece (f := φ δ) (a := 0) (b := 8 * δ / 5) (by linarith) (by fun_prop)
    (fun x hx => φ_p1 h0 h1 hx)
  obtain ⟨i2, e2⟩ := piece (f := φ δ) (a := 8 * δ / 5) (b := 4 * δ) (by linarith) (by fun_prop)
    (fun x hx => φ_p2 h0 h1 hx)
  obtain ⟨i3, e3⟩ := piece (f := φ δ) (a := 4 * δ) (b := 1 - 8 * δ) (by linarith) (by fun_prop)
    (fun x hx => φ_p3 hx)
  obtain ⟨i4, e4⟩ := piece (f := φ δ) (a := 1 - 8 * δ) (b := 1 - 2 * δ) (by linarith) (by fun_prop)
    (fun x hx => φ_p4 h0 hx)
  obtain ⟨i5, e5⟩ := piece (f := φ δ) (a := 1 - 2 * δ) (b := 1) (by linarith) (by fun_prop)
    (fun x hx => φ_p5 h0 hx)
  -- pieces of [δ, 1/2 - δ]
  obtain ⟨j1, f1⟩ := piece (f := φ δ) (a := δ) (b := 8 * δ / 5) (by linarith) (by fun_prop)
    (fun x hx => φ_p1 h0 h1 ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨j3, f3⟩ := piece (f := φ δ) (a := 4 * δ) (b := 1 / 2 - δ) (by linarith) (by fun_prop)
    (fun x hx => φ_p3 ⟨hx.1, by linarith [hx.2]⟩)
  have I1 : ∫ x in (0:ℝ)..1, φ δ x = (∫ x in (0:ℝ)..(8 * δ / 5), φ δ x) + (∫ x in (8 * δ / 5)..(4 * δ), φ δ x)
      + (∫ x in (4 * δ)..(1 - 8 * δ), φ δ x) + (∫ x in (1 - 8 * δ)..(1 - 2 * δ), φ δ x)
      + (∫ x in (1 - 2 * δ)..1, φ δ x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_add_adjacent_intervals
      (i1.trans i2) i3, intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
      intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5]
  have I2 : ∫ x in δ..(1 / 2 - δ), φ δ x = (∫ x in δ..(8 * δ / 5), φ δ x) + (∫ x in (8 * δ / 5)..(4 * δ), φ δ x)
      + (∫ x in (4 * δ)..(1 / 2 - δ), φ δ x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals j1 i2,
      intervalIntegral.integral_add_adjacent_intervals (j1.trans i2) j3]
  have iall : IntervalIntegrable (φ δ) volume 0 1 := (((i1.trans i2).trans i3).trans i4).trans i5
  have jall : IntervalIntegrable (φ δ) volume δ (1 / 2 - δ) := (j1.trans i2).trans j3
  have hA : Integrable (φ δ) (volume.restrict (Icc (0:ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp iall
  have hB : Integrable (φ δ) (volume.restrict (Icc δ (1 / 2 - δ))) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp jall
  have hc : (0:ℝ) ≤ (2 / 3) / (1 / 2 - 2 * δ) := div_nonneg (by norm_num) (by linarith)
  rw [G, integral_add_measure (hA.smul_measure ENNReal.ofReal_ne_top) (hB.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by linarith), I1, I2, e1, e2, e3, e4, e5, f1, f3,
    int_quad, int_quad, int_quad, int_quad, int_quad, int_quad, int_quad]
  have hne : (1 : ℝ) - 4 * δ ≠ 0 := by linarith
  have hne2 : (1 / 2 : ℝ) - 2 * δ ≠ 0 := by linarith
  have hne3 : (1 : ℝ) - δ * 4 ≠ 0 := by intro h; linarith
  have hne4 : (125 : ℝ) * (1 - 4 * δ) ≠ 0 := by intro h; linarith
  have hc2 : (2 / 3 : ℝ) / (1 / 2 - 2 * δ) = 4 / (3 * (1 - 4 * δ)) := by
    rw [div_eq_div_iff hne2 (by intro h; linarith)]; ring
  simp only [smul_eq_mul]
  rw [hc2, eq_div_iff hne4]
  simp only [div_eq_mul_inv]
  ring_nf
  have hinv3 : (3 - δ * 12) * (3 - δ * 12)⁻¹ = 1 := mul_inv_cancel₀ (by intro h; linarith)
  linear_combination (-2232 * δ ^ 3) * hinv3


/-! ### Helper lemmas for weak duality -/

/-- `G δ` puts no mass outside `[0,1]`. -/
lemma G_compl_Icc {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 8) : G δ (Icc (0:ℝ) 1)ᶜ = 0 := by
  have hm : MeasurableSet (Icc (0:ℝ) 1)ᶜ := measurableSet_Icc.compl
  simp only [G, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, Measure.restrict_apply hm]
  have hsub : Icc δ (1 / 2 - δ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have e1 : (Icc (0:ℝ) 1)ᶜ ∩ Icc 0 1 = ∅ := compl_inter_self _
  have e2 : (Icc (0:ℝ) 1)ᶜ ∩ Icc δ (1 / 2 - δ) = ∅ :=
    Set.eq_empty_of_subset_empty (fun x hx => hx.1 (hsub hx.2))
  rw [e1, e2]; simp

/-- Coordinates of a coupling lie in `[0,1]` almost surely. -/
lemma coord_mem {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 8) {μ : Measure (ℝ × ℝ × ℝ)} {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Measurable f) (hmap : μ.map f = G δ) : ∀ᵐ p ∂μ, f p ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  have : μ {p | f p ∉ Icc (0:ℝ) 1} = μ.map f (Icc (0:ℝ) 1)ᶜ := by
    rw [Measure.map_apply hf measurableSet_Icc.compl]; rfl
  rw [this, hmap, G_compl_Icc h0 h1]

/-- Weak duality: any feasible `φ` gives a lower bound on every coupling's cost. -/
theorem weak_duality (δ : ℝ) (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hbdd : ∃ C, ∀ x, |ψ x| ≤ C)
    (hfeas : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ x₃ ∈ Icc (0 : ℝ) 1,
      ψ x₁ + ψ x₂ + ψ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2)
    (μ : Measure (ℝ × ℝ × ℝ)) (hμ : IsCoupling δ μ) (h0 : 0 < δ) (h1 : δ < 1 / 8) :
    3 * ∫ x, ψ x ∂(G δ) ≤ ∫ p, cost p ∂μ := by
  obtain ⟨hprob, hm1, hm2, hm3⟩ := hμ
  have := hprob
  obtain ⟨C, hC⟩ := hbdd
  have mf1 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
  have mf2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_snd.fst
  have mf3 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.snd
  have a1 := coord_mem h0 h1 mf1 hm1
  have a2 := coord_mem h0 h1 mf2 hm2
  have a3 := coord_mem h0 h1 mf3 hm3
  -- integrability
  have intψ : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Measurable f → Integrable (fun p => ψ (f p)) μ := by
    intro f hf
    exact Integrable.mono' (integrable_const C) (hψ.comp hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC (f p))
  have i1 := intψ mf1
  have i2 := intψ mf2
  have i3 := intψ mf3
  have icost : Integrable cost μ := by
    refine Integrable.mono' (integrable_const (4 : ℝ)) ?_ ?_
    · exact (by unfold cost; fun_prop : Continuous cost).measurable.aestronglyMeasurable
    · filter_upwards [a1, a2, a3] with p h1' h2' h3'
      simp only [cost, Real.norm_eq_abs, abs_pow, sq_abs]
      nlinarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
  -- the three integrals of ψ
  have e : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Measurable f → μ.map f = G δ → ∫ p, ψ (f p) ∂μ = ∫ x, ψ x ∂(G δ) := by
    intro f hf hmap
    rw [← hmap, integral_map hf.aemeasurable hψ.aestronglyMeasurable]
  have hsum : ∫ p, (ψ p.1 + ψ p.2.1 + ψ p.2.2) ∂μ = 3 * ∫ x, ψ x ∂(G δ) := by
    rw [integral_add (f := fun p : ℝ × ℝ × ℝ => ψ p.1 + ψ p.2.1) (g := fun p : ℝ × ℝ × ℝ => ψ p.2.2) (i1.add i2) i3,
      integral_add (f := fun p : ℝ × ℝ × ℝ => ψ p.1) (g := fun p : ℝ × ℝ × ℝ => ψ p.2.1) i1 i2, e mf1 hm1, e mf2 hm2, e mf3 hm3]; ring
  rw [← hsum]
  refine integral_mono_ae ((i1.add i2).add i3) icost ?_
  filter_upwards [a1, a2, a3] with p h1' h2' h3'
  exact hfeas _ h1' _ h2' _ h3'


/-! ## The plateau pairing (statement (P)) -/

/-- The permutation of `{0, …, 19}` used by the AB pieces. -/
def PI : List ℕ := [1, 0, 3, 2, 7, 8, 11, 4, 5, 6, 17, 18, 9, 10, 19, 12, 13, 14, 15, 16]

/-- `PI` is a permutation of `0, …, 19`. (Proved.) -/
theorem PI_perm : PI.Perm (List.range 20) := by decide

/-- Its displacements are ten `-3`s and two each of `-1, 1, 3, 5, 7`; they sum to 0 (the mean condition). (Proved.) -/
theorem PI_displacements :
    ((List.range 20).map (fun j => ((PI.getD j 0 : ℕ) : ℤ) - (j : ℤ))).Perm
      [-3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -1, -1, 1, 1, 3, 3, 5, 5, 7, 7] := by decide

/-- Member supply on `[0, 8/5]`: density 1 on `[0,1)`, density 5 on `[1, 8/5]`. -/
def mu0 : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1) + (5 : ENNReal) • volume.restrict (Icc (1 : ℝ) (8 / 5))

/-- The AB pair generated by `a ∈ [0,1]`: an explicit piecewise-affine map (20 affine pieces); on piece
`j = ⌊20a⌋` the partner `b` is a reflection onto the `PI j`-th sum cell. -/
def abPair (a : ℝ) : ℝ × ℝ :=
  let j : ℕ := min (⌊20 * a⌋₊) 19
  let S : ℝ := 6 / 5 + (PI.getD j 0 : ℝ) / 20
  (a, S + ((j : ℝ) + 1) / 20 - 2 * a)

/-- The plateau pairing: AB pairs from `a ~ Unif[0,1]` under the piecewise-affine map `abPair` (20 affine pieces),
and BB pairs `(σ, σ)` (one affine map) with density 2 on `[11/10, 8/5]`. -/
def plateauPairing : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map abPair +
    ((2 : ENNReal) • volume.restrict (Icc (11 / 10 : ℝ) (8 / 5))).map (fun s => (s, s))

/-! ## Main lower bound -/

lemma G_univ {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : G δ univ = 1 := by
  have hc : (0:ℝ) ≤ (2 / 3) / (1 / 2 - 2 * δ) := div_nonneg (by norm_num) (by linarith)
  simp only [G, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hc (by linarith))]
  have hne : (1 / 2 : ℝ) - 2 * δ ≠ 0 := by intro h; linarith
  have hne' : (1 : ℝ) - δ * 4 ≠ 0 := by intro h; linarith
  rw [show (1 / 3 : ℝ) * (1 - 0) + 2 / 3 / (1 / 2 - 2 * δ) * (1 / 2 - δ - δ) = 1 by
    rw [show (1 / 2 : ℝ) - δ - δ = 1 / 2 - 2 * δ by ring, div_mul_cancel₀ _ hne]; norm_num]
  simp

lemma G_isProb {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : IsProbabilityMeasure (G δ) := ⟨G_univ h0 h1⟩

lemma α_meas : Measurable α := by
  unfold α
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const)

lemma β_meas : Measurable β := by
  unfold β
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const)

lemma φ_meas (δ : ℝ) : Measurable (φ δ) := by
  unfold φ
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((α_meas.comp (by fun_prop)).const_mul _)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((β_meas.comp (by fun_prop)).const_mul _).neg measurable_const)

lemma α_nonneg (l : ℝ) : 0 ≤ α l := by
  unfold α; split_ifs <;> nlinarith [sq_nonneg (8 - l)]

lemma β_le (s : ℝ) (hs : 0 ≤ s) : β s ≤ 168 / 25 := by
  unfold β; split_ifs <;> nlinarith

lemma φ_abs_le {δ x : ℝ} (h0 : 0 < δ) (hx : x ∈ Icc (0:ℝ) 1) : |φ δ x| ≤ 12 * δ ^ 2 := by
  by_cases H : 1 - 8 * δ ≤ x
  · rw [φ_high H, abs_of_nonneg (mul_nonneg (sq_nonneg δ) (α_nonneg _))]
    have hl : 0 ≤ (1 - x) / δ := div_nonneg (by linarith [hx.2]) h0.le
    nlinarith [α_le_12 _ hl, sq_nonneg δ]
  · rw [φ_low h0 H, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg δ) (β_nonneg _))]
    have hs : 0 ≤ x / δ := div_nonneg hx.1 h0.le
    nlinarith [β_le _ hs, sq_nonneg δ]

/-- The product coupling witnesses that the set defining `V δ` is nonempty. -/
lemma coupling_exists {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) :
    ∃ μ, IsCoupling δ μ := by
  have := G_isProb h0 h1
  refine ⟨(G δ).prod ((G δ).prod (G δ)), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · have h := Measure.map_map (μ := (G δ).prod ((G δ).prod (G δ))) (measurable_fst (α := ℝ) (β := ℝ))
      (measurable_snd (α := ℝ) (β := ℝ × ℝ))
    simp only [Function.comp_def] at h
    rw [← h, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · have h := Measure.map_map (μ := (G δ).prod ((G δ).prod (G δ))) (measurable_snd (α := ℝ) (β := ℝ))
      (measurable_snd (α := ℝ) (β := ℝ × ℝ))
    simp only [Function.comp_def] at h
    rw [← h, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- **Main lower bound (exact form).** For `0 < δ ≤ 1/22`, `V δ ≥ 144δ³(5 − 82δ)/(125(1 − 4δ))`. -/
theorem main_lower_exact (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 22) :
    144 * δ ^ 3 * (5 - 82 * δ) / (125 * (1 - 4 * δ)) ≤ V δ := by
  obtain ⟨μ₀, hμ₀⟩ := coupling_exists h0 (by linarith)
  refine le_csInf ⟨_, μ₀, hμ₀, rfl⟩ ?_
  rintro c ⟨μ, hμ, rfl⟩
  -- truncate φ to [0,1] so that it is bounded on ℝ
  set ψ : ℝ → ℝ := (Icc (0:ℝ) 1).indicator (φ δ) with hψdef
  have hψm : Measurable ψ := (φ_meas δ).indicator measurableSet_Icc
  have hψb : ∃ C, ∀ x, |ψ x| ≤ C := ⟨12 * δ ^ 2, fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [hψdef, indicator_of_mem hx]; exact φ_abs_le h0 hx
    · rw [hψdef, indicator_of_notMem hx, abs_zero]; positivity⟩
  have hψf : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ x₃ ∈ Icc (0 : ℝ) 1,
      ψ x₁ + ψ x₂ + ψ x₃ ≤ (x₁ + x₂ + x₃ - 1) ^ 2 := by
    intro x₁ h₁ x₂ h₂ x₃ h₃
    rw [hψdef, indicator_of_mem h₁, indicator_of_mem h₂, indicator_of_mem h₃]
    exact dual_pointwise δ h0 h1 x₁ x₂ x₃ h₁ h₂ h₃
  have hint : ∫ x, ψ x ∂(G δ) = ∫ x, φ δ x ∂(G δ) := by
    refine integral_congr_ae ?_
    have hG : ∀ᵐ x ∂(G δ), x ∈ Icc (0:ℝ) 1 := by
      rw [ae_iff]; exact G_compl_Icc h0 (by linarith)
    filter_upwards [hG] with x hx
    rw [hψdef, indicator_of_mem hx]
  have hwd := weak_duality δ ψ hψm hψb hψf μ hμ h0 (by linarith)
  rw [hint, dual_integral δ h0 h1] at hwd
  exact hwd

/-- The lower bound of Theorem 1.3 of the paper, in its stated form, on the wider range `0 < δ ≤ 1/22`. -/
theorem main_lower (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 22) :
    144 / 25 * δ ^ 3 - 8928 / 125 * δ ^ 4 / (1 - 4 * δ) ≤ V δ := by
  have e : 144 / 25 * δ ^ 3 - 8928 / 125 * δ ^ 4 / (1 - 4 * δ)
      = 144 * δ ^ 3 * (5 - 82 * δ) / (125 * (1 - 4 * δ)) := by
    have hne : (1 : ℝ) - 4 * δ ≠ 0 := by intro h; linarith
    have hne' : (1 : ℝ) - δ * 4 ≠ 0 := by intro h; linarith
    have hu : (1 - 4 * δ) * (1 - 4 * δ)⁻¹ = 1 := mul_inv_cancel₀ hne
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (-(144 / 25) * δ ^ 3) * hu
  rw [e]; exact main_lower_exact δ h0 h1

/-- Corollary with a uniform quartic constant: `V δ ≥ (144/25)δ³ − (10912/125)δ⁴` on `0 < δ ≤ 1/22`. -/
theorem main_lower_C (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 22) :
    144 / 25 * δ ^ 3 - 10912 / 125 * δ ^ 4 ≤ V δ := by
  refine le_trans ?_ (main_lower δ h0 h1)
  have hpos : (0 : ℝ) < 1 - 4 * δ := by linarith
  have key : 8928 / 125 * δ ^ 4 / (1 - 4 * δ) ≤ 10912 / 125 * δ ^ 4 := by
    rw [div_le_iff₀ hpos]; nlinarith [pow_pos h0 4]
  linarith

end MixLean
