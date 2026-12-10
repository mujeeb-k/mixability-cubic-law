import MixLean.Statements

/-!
# Definitions audit

Lean checks proofs, not whether definitions mean what the paper means. These lemmas pin the Lean definitions
`G`, `IsCoupling`, `cost` and `V` to the paper's: `G δ` is a probability measure with the paper's masses on the
three pieces and mean `1/3`; a coupling is exactly a probability measure on `ℝ × ℝ × ℝ` whose three coordinate
projections have law `G δ`; the cost is `(x₁ + x₂ + x₃ - 1)²`; `V δ` is the infimum of the expected cost over
couplings, and the coupling set is nonempty (the product coupling is admissible).
-/

open MeasureTheory Set

noncomputable section

namespace MixLean

/-- `G δ` is a probability measure for `0 < δ < 1/4`. -/
theorem G_isProbabilityMeasure {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : IsProbabilityMeasure (G δ) :=
  G_isProb h0 h1

/-- Mass of the first piece: `G δ [0, δ) = δ/3`. -/
theorem G_Ico_zero {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : G δ (Ico 0 δ) = ENNReal.ofReal (δ / 3) := by
  have e1 : Ico 0 δ ∩ Icc (0:ℝ) 1 = Ico 0 δ := inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
  have e2 : Ico 0 δ ∩ Icc δ (1 / 2 - δ) = ∅ :=
    eq_empty_of_subset_empty (fun x hx => by obtain ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ := hx; linarith)
  simp only [G, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.restrict_apply measurableSet_Ico, e1, e2, measure_empty, smul_zero, add_zero, Real.volume_Ico,
    smul_eq_mul, sub_zero]
  rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Mass of the middle piece: `G δ [δ, 1/2 - δ] = (1/3)(1/2 - 2δ) + 2/3`. -/
theorem G_Icc_mid {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) :
    G δ (Icc δ (1 / 2 - δ)) = ENNReal.ofReal (1 / 3 * (1 / 2 - 2 * δ) + 2 / 3) := by
  have e1 : Icc δ (1 / 2 - δ) ∩ Icc (0:ℝ) 1 = Icc δ (1 / 2 - δ) :=
    inter_eq_left.mpr (Icc_subset_Icc (by linarith) (by linarith))
  have hne : (1 / 2 : ℝ) - 2 * δ ≠ 0 := by intro h; linarith
  have hc : (0:ℝ) ≤ (2 / 3) / (1 / 2 - 2 * δ) := div_nonneg (by norm_num) (by linarith)
  simp only [G, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.restrict_apply measurableSet_Icc, e1, inter_self, Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg hc (by linarith))]
  congr 1
  rw [show (1 / 2 : ℝ) - δ - δ = 1 / 2 - 2 * δ by ring, div_mul_cancel₀ _ hne]

/-- Mass of the top piece: `G δ (1/2 - δ, 1] = (1/3)(1/2 + δ)`. -/
theorem G_Ioc_top {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) :
    G δ (Ioc (1 / 2 - δ) 1) = ENNReal.ofReal (1 / 3 * (1 / 2 + δ)) := by
  have e1 : Ioc (1 / 2 - δ) 1 ∩ Icc (0:ℝ) 1 = Ioc (1 / 2 - δ) 1 :=
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
  have e2 : Ioc (1 / 2 - δ) 1 ∩ Icc δ (1 / 2 - δ) = ∅ :=
    eq_empty_of_subset_empty (fun x hx => by obtain ⟨⟨h1', _⟩, ⟨_, h4⟩⟩ := hx; linarith)
  simp only [G, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.restrict_apply measurableSet_Ioc, e1, e2, measure_empty, smul_zero, add_zero, Real.volume_Ioc,
    smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- The mean of `G δ` is exactly `1/3`. -/
theorem G_mean {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) : ∫ x, x ∂(G δ) = 1 / 3 := by
  have hA : Integrable (fun x : ℝ => x) (volume.restrict (Icc (0:ℝ) 1)) := continuous_id.integrableOn_Icc
  have hB : Integrable (fun x : ℝ => x) (volume.restrict (Icc δ (1 / 2 - δ))) := continuous_id.integrableOn_Icc
  have hc : (0:ℝ) ≤ (2 / 3) / (1 / 2 - 2 * δ) := div_nonneg (by norm_num) (by linarith)
  have hne : (1 / 2 : ℝ) - 2 * δ ≠ 0 := by intro h; linarith
  rw [G, integral_add_measure (hA.smul_measure ENNReal.ofReal_ne_top) (hB.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by linarith), integral_id, integral_id]
  simp only [smul_eq_mul]
  rw [show ((1 / 2 : ℝ) - δ) ^ 2 - δ ^ 2 = (1 / 2 - 2 * δ) / 2 by ring,
    show ((1 / 2 : ℝ) - 2 * δ) / 2 / 2 = (1 / 2 - 2 * δ) * (1 / 4) by ring, ← mul_assoc, div_mul_cancel₀ _ hne]
  norm_num

/-- The product coupling `G δ ⊗ G δ ⊗ G δ` is admissible. -/
theorem product_isCoupling {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) :
    IsCoupling δ ((G δ).prod ((G δ).prod (G δ))) := by
  have := G_isProb h0 h1
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · have h := Measure.map_map (μ := (G δ).prod ((G δ).prod (G δ))) (measurable_fst (α := ℝ) (β := ℝ))
      (measurable_snd (α := ℝ) (β := ℝ × ℝ))
    simp only [Function.comp_def] at h
    rw [← h, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · have h := Measure.map_map (μ := (G δ).prod ((G δ).prod (G δ))) (measurable_snd (α := ℝ) (β := ℝ))
      (measurable_snd (α := ℝ) (β := ℝ × ℝ))
    simp only [Function.comp_def] at h
    rw [← h, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- A coupling is exactly: a probability measure whose three coordinate projections have law `G δ`. -/
theorem isCoupling_iff {δ : ℝ} {μ : Measure (ℝ × ℝ × ℝ)} :
    IsCoupling δ μ ↔ IsProbabilityMeasure μ ∧ μ.map Prod.fst = G δ ∧
      μ.map (Prod.fst ∘ Prod.snd) = G δ ∧ μ.map (Prod.snd ∘ Prod.snd) = G δ := Iff.rfl

/-- The cost is `(x₁ + x₂ + x₃ - 1)²`. -/
theorem cost_apply (x₁ x₂ x₃ : ℝ) : cost (x₁, x₂, x₃) = (x₁ + x₂ + x₃ - 1) ^ 2 := rfl

/-- `V δ` is the infimum of the expected cost over couplings. -/
theorem V_def (δ : ℝ) : V δ = sInf {c | ∃ μ, IsCoupling δ μ ∧ c = ∫ p, cost p ∂μ} := rfl

/-- The set defining `V δ` is nonempty, so the `sInf` is not the junk value `sInf ∅ = 0`; and it is bounded below
by `0`. -/
theorem V_set_nonempty_bdd {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 4) :
    {c | ∃ μ, IsCoupling δ μ ∧ c = ∫ p, cost p ∂μ}.Nonempty ∧
      BddBelow {c | ∃ μ, IsCoupling δ μ ∧ c = ∫ p, cost p ∂μ} :=
  ⟨⟨_, _, product_isCoupling h0 h1, rfl⟩,
    ⟨0, by rintro c ⟨μ, -, rfl⟩; exact integral_nonneg (fun p => sq_nonneg _)⟩⟩

end MixLean
