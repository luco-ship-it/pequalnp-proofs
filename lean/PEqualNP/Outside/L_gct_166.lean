import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hconst hsum
  let V : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range g)
  let W : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range fun j => g j - 1)
  have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range g)
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range fun j => g j - 1)
  have h1V : (1 : MvPolynomial (Fin d) ℂ) ∈ V := by
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsumV : (∑ j : Fin q, g j) ∈ V :=
      Submodule.sum_mem V (fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    rw [hsum] at hsumV
    have hsmul := Submodule.smul_mem V ((q : ℂ)⁻¹) hsumV
    have heq : (q : ℂ)⁻¹ • MvPolynomial.C (q : ℂ) = (1 : MvPolynomial (Fin d) ℂ) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul, inv_mul_cancel₀ hq_ne, map_one]
    rwa [heq] at hsmul
  have hWV : W ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.sub_mem V (Submodule.subset_span ⟨j, rfl⟩) h1V
  have hW_const : ∀ x ∈ W, MvPolynomial.constantCoeff x = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => MvPolynomial.constantCoeff y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      rw [map_sub, hconst j, map_one, sub_self]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.constantCoeff_C, ha, mul_zero]
  have h1_not_W : (1 : MvPolynomial (Fin d) ℂ) ∉ W := by
    intro h1W
    have h0 := hW_const 1 h1W
    rw [map_one] at h0
    exact one_ne_zero h0
  have hW_lt_V : W < V := lt_of_le_of_ne hWV (fun h => h1_not_W (h ▸ h1V))
  have hrank : Module.finrank ℂ W < Module.finrank ℂ V :=
    Submodule.finrank_lt_finrank_of_lt hW_lt_V
  let b := Module.finBasis ℂ W
  let s : Finset (MvPolynomial (Fin d) ℂ) := Finset.univ.image (fun i => (b i : MvPolynomial (Fin d) ℂ))
  refine ⟨s, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      have hmem : (b i : MvPolynomial (Fin d) ℂ) ∈ W := (b i).2
      refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (Set.range fun j => g j - 1)) ?_ ?_ ?_ ?_ hmem
      · intro y hy
        exact Ideal.subset_span hy
      · exact Ideal.zero_mem _
      · intro y z _ _ hy hz
        exact Ideal.add_mem _ hy hz
      · intro c y _ hy
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact Ideal.mul_mem_left _ _ hy
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hjW : g j - 1 ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hlin : (⟨g j - 1, hjW⟩ : W) = ∑ i, b.repr ⟨g j - 1, hjW⟩ i • b i :=
        (b.sum_repr ⟨g j - 1, hjW⟩).symm
      have hval : g j - 1 = ∑ i, b.repr ⟨g j - 1, hjW⟩ i • (b i : MvPolynomial (Fin d) ℂ) := by
        have h1 := congr_arg W.subtype hlin
        simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
      dsimp only
      rw [hval]
      refine Ideal.sum_mem _ (fun i _ => ?_)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · have hcard : s.card ≤ Module.finrank ℂ W := by
      calc s.card ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ W))).card := Finset.card_image_le
        _ = Module.finrank ℂ W := by simp
    change s.card + 1 ≤ Module.finrank ℂ V
    omega
