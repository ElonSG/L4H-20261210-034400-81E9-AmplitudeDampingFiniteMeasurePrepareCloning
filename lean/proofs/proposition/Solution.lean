import Target

open scoped BigOperators ComplexOrder Matrix
open MeasureTheory Filter

private noncomputable def AD81.kraus (γ : ℝ) :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)], !![0, (Real.sqrt γ : ℂ); 0, 0]]

private theorem AD81.choi_channel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    adCloningIsQubitChannelChoi (adCloningChoi γ) := by
  classical
  let V : Matrix ADCloningQubitIndex (Fin 2) ℂ := fun x k => AD81.kraus γ k x.2 x.1
  constructor
  · change (V * Vᴴ).PosSemidef
    exact Matrix.posSemidef_self_mul_conjTranspose V
  · intro r r'
    have hγ0 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hγ.1
    have hγ1 : (Real.sqrt (1-γ) : ℂ) * (Real.sqrt (1-γ) : ℂ) = ((1-γ : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hγ.2)
    fin_cases r <;> fin_cases r' <;>
      norm_num [adCloningChoi, Fin.sum_univ_two, hγ0, hγ1]

private theorem AD81.continuous_kraus (k x y : Fin 2) :
    Continuous (fun γ : ℝ => AD81.kraus γ k x y) := by
  have h0 : Continuous (fun γ : ℝ => (Real.sqrt γ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sqrt
  have h1 : Continuous (fun γ : ℝ => (Real.sqrt (1-γ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  fin_cases k <;> fin_cases x <;> fin_cases y <;> simp [AD81.kraus] <;>
    first | exact h0 | exact h1 | exact continuous_const

private theorem AD81.continuous_choi (x y : ADCloningQubitIndex) :
    Continuous (fun γ => adCloningChoi γ x y) := by
  change Continuous (fun γ => ∑ k : Fin 2,
    AD81.kraus γ k x.2 x.1 * star (AD81.kraus γ k y.2 y.1))
  exact continuous_finsetSum _ fun k _ =>
    (AD81.continuous_kraus k x.2 x.1).mul
      (continuous_star.comp (AD81.continuous_kraus k y.2 y.1))

private theorem AD81.continuous_pairing {N : ℕ} (T : ADCloningMatrix N) :
    Continuous (fun γ => Matrix.trace (T * adCloningChoiPower N γ)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    adCloningChoiPower, adCloningChoiProduct]
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => AD81.continuous_choi (y i) (x i))

private def AD81.base (N : ℕ) : ADCloningIndex N := fun _ => (0, 0)

private def AD81.mark {N : ℕ} (j : Fin N) : ADCloningIndex N :=
  fun i => if i = j then (1, 1) else (0, 0)

private theorem AD81.choi00 (γ : ℝ) : adCloningChoi γ (0, 0) (0, 0) = 1 := by
  norm_num [adCloningChoi, Fin.sum_univ_two]

private theorem AD81.choi01 (γ : ℝ) :
    adCloningChoi γ (0, 0) (1, 1) = (Real.sqrt (1-γ) : ℂ) := by
  norm_num [adCloningChoi, Fin.sum_univ_two]

private theorem AD81.choi11 (γ : ℝ) :
    adCloningChoi γ (1, 1) (1, 1) = (Real.sqrt (1-γ) : ℂ) ^ 2 := by
  norm_num [adCloningChoi, Fin.sum_univ_two, pow_two]

private theorem AD81.power00 (N : ℕ) (γ : ℝ) :
    adCloningChoiPower N γ (AD81.base N) (AD81.base N) = 1 := by
  simp [adCloningChoiPower, adCloningChoiProduct, AD81.base, AD81.choi00]

private theorem AD81.power01 {N : ℕ} (j : Fin N) (γ : ℝ) :
    adCloningChoiPower N γ (AD81.base N) (AD81.mark j) = (Real.sqrt (1-γ) : ℂ) := by
  unfold adCloningChoiPower adCloningChoiProduct
  rw [Finset.prod_eq_single j]
  · simp [AD81.base, AD81.mark, AD81.choi01]
  · intro i _ hij
    simp [AD81.base, AD81.mark, hij, AD81.choi00]
  · simp

private theorem AD81.power11 {N : ℕ} (j : Fin N) (γ : ℝ) :
    adCloningChoiPower N γ (AD81.mark j) (AD81.mark j) = (Real.sqrt (1-γ) : ℂ) ^ 2 := by
  unfold adCloningChoiPower adCloningChoiProduct
  rw [Finset.prod_eq_single j]
  · simp [AD81.mark, AD81.choi11]
  · intro i _ hij
    simp [AD81.mark, hij, AD81.choi00]
  · simp

private theorem AD81.diag_le_one {N : ℕ} {M : ADCloningMatrix N}
    (hM : adCloningIsChannelChoi M) : (M (AD81.base N) (AD81.base N)).re ≤ 1 := by
  classical
  let r : Fin N → Fin 2 := fun _ => 0
  let f (o : Fin N → Fin 2) : ℝ :=
    (M (fun i => (r i, o i)) (fun i => (r i, o i))).re
  have hn (o : Fin N → Fin 2) : 0 ≤ f o :=
    (Complex.nonneg_iff.mp hM.1.diag_nonneg).1
  have hsum : (∑ o, f o) = 1 := by
    have he : (∑ o : Fin N → Fin 2, M (fun i => (r i, o i)) (fun i => (r i, o i))) = 1 :=
      by simpa using hM.2 r r
    simpa only [f, Complex.re_sum, Complex.one_re] using congrArg Complex.re he
  have := Finset.single_le_sum (f := f) (fun o _ => hn o) (Finset.mem_univ r)
  rw [hsum] at this
  exact this

private theorem AD81.quadratic {ι : Type*} {K : Matrix ι ι ℂ} (hK : K.PosSemidef)
    (x y : ι) (s : ℝ) :
    0 ≤ s^2 * (K x x).re - 2*s * (K x y).re + (K y y).re := by
  let e : Fin 2 → ι := ![x, y]
  let v : Fin 2 → ℂ := ![(-s : ℝ), 1]
  have h := (Complex.nonneg_iff.mp ((hK.submatrix e).dotProduct_mulVec_nonneg v)).1
  have hsym : (K y x).re = (K x y).re := by
    simpa using congrArg Complex.re (hK.1.apply x y)
  simp [e, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Complex.add_re, Complex.mul_re, Complex.mul_im, hsym] at h
  nlinarith only [h]

private theorem AD81.concentration {Ω : Type} [MeasurableSpace Ω]
    {N : ℕ} (j : Fin N) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → ADCloningMatrix N) (hK : ∀ ω, adCloningIsChannelChoi (K ω))
    (s : ℝ)
    (hInt : ∀ x y : ADCloningIndex N, Integrable (fun ω => K ω x y) μ)
    (h00 : (∫ ω, K ω (AD81.base N) (AD81.base N) ∂μ) = 1)
    (h01 : (∫ ω, K ω (AD81.base N) (AD81.mark j) ∂μ) = (s : ℂ))
    (h11 : (∫ ω, K ω (AD81.mark j) (AD81.mark j) ∂μ) = (s : ℂ)^2) :
    ∀ᵐ ω ∂μ, (K ω (AD81.base N) (AD81.mark j)).re = s := by
  let a (ω : Ω) := (K ω (AD81.base N) (AD81.base N)).re
  let b (ω : Ω) := (K ω (AD81.base N) (AD81.mark j)).re
  let c (ω : Ω) := (K ω (AD81.mark j) (AD81.mark j)).re
  have haI : Integrable a μ := (hInt _ _).re
  have hbI : Integrable b μ := (hInt _ _).re
  have hcI : Integrable c μ := (hInt _ _).re
  have ha : (∫ ω, a ω ∂μ) = 1 := by
    change (∫ ω, RCLike.re (K ω (AD81.base N) (AD81.base N)) ∂μ) = _
    rw [integral_re (hInt (AD81.base N) (AD81.base N)), h00]
    exact Complex.one_re
  have hb : (∫ ω, b ω ∂μ) = s := by
    change (∫ ω, RCLike.re (K ω (AD81.base N) (AD81.mark j)) ∂μ) = _
    rw [integral_re (hInt (AD81.base N) (AD81.mark j)), h01]
    exact Complex.ofReal_re s
  have hc : (∫ ω, c ω ∂μ) = s^2 := by
    change (∫ ω, RCLike.re (K ω (AD81.mark j) (AD81.mark j)) ∂μ) = _
    rw [integral_re (hInt (AD81.mark j) (AD81.mark j)), h11, ← Complex.ofReal_pow]
    exact Complex.ofReal_re (s^2)
  have ha_ae : ∀ᵐ ω ∂μ, a ω = 1 := by
    have hle : a ≤ᵐ[μ] (fun _ => (1 : ℝ)) :=
      Filter.Eventually.of_forall (fun ω => AD81.diag_le_one (hK ω))
    apply (integral_eq_iff_of_ae_le haI (integrable_const _) hle).mp
    simp [ha]
  let q (ω : Ω) : ℝ := s^2 * a ω - 2*s * b ω + c ω
  have hleft : Integrable (fun ω => s^2 * a ω - 2*s * b ω) μ :=
    (haI.const_mul (s^2)).sub (hbI.const_mul (2*s))
  have hqI : Integrable q μ := hleft.add hcI
  have hq : ∀ ω, 0 ≤ q ω := fun ω => AD81.quadratic (hK ω).1 _ _ s
  have hq0 : (∫ ω, q ω ∂μ) = 0 := by
    change (∫ ω, s^2 * a ω - 2*s * b ω + c ω ∂μ) = 0
    rw [integral_add hleft hcI, integral_sub (haI.const_mul _) (hbI.const_mul _)]
    simp only [integral_const_mul, ha, hb, hc]
    ring
  have hq_ae := (integral_eq_zero_iff_of_nonneg hq hqI).mp hq0
  filter_upwards [ha_ae, hq_ae] with ω haω hqω
  change s^2 * a ω - 2*s * b ω + c ω = 0 at hqω
  have hminimum : 0 ≤ (b ω)^2 * a ω - 2 * b ω * b ω + c ω :=
    AD81.quadratic (hK ω).1 _ _ (b ω)
  rw [haω] at hminimum hqω
  have hz : (b ω - s)^2 = 0 := le_antisymm (by nlinarith only [hminimum, hqω]) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N hN h
  obtain ⟨Ω, m, h⟩ := h
  let _ : MeasurableSpace Ω := m
  obtain ⟨tester, K, hmeas, hK, hexact⟩ := h
  let j : Fin N := ⟨0, by omega⟩
  let μ (γ : ℝ) : Measure Ω := tester.law (fun _ => adCloningChoi γ)
  have hprob (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (μ γ) :=
    tester.law_probability _ (fun _ => AD81.choi_channel hγ)
  let b (ω : Ω) := (K ω (AD81.base N) (AD81.mark j)).re
  let B : Set Ω := {ω | b ω = 0}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun (Complex.continuous_re.measurable.comp (hmeas _ _)) measurable_const
  have hconc (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᵐ ω ∂(μ γ), b ω = Real.sqrt (1-γ) := by
    let _ : IsProbabilityMeasure (μ γ) := hprob γ hγ
    exact AD81.concentration j (μ γ) K hK (Real.sqrt (1-γ))
      (fun x y => (hexact γ hγ x y).1)
      ((hexact γ hγ _ _).2.trans (AD81.power00 N γ))
      ((hexact γ hγ _ _).2.trans (AD81.power01 j γ))
      ((hexact γ hγ _ _).2.trans (AD81.power11 j γ))
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hmass1 : μ 1 B = 1 := by
    let _ : IsProbabilityMeasure (μ 1) := hprob 1 hone
    have hz : ∀ᵐ ω ∂(μ 1), b ω = 0 := by simpa using hconc 1 hone
    have hc : μ 1 Bᶜ = 0 := ae_iff.mp hz
    simpa [hc] using (measure_add_measure_compl (μ := μ 1) hB)
  let F (γ : ℝ) := Matrix.trace (tester.effect B * adCloningChoiPower N γ)
  have hF : Continuous F := AD81.continuous_pairing (tester.effect B)
  have htrace (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : ((μ γ B).toReal : ℂ) = F γ :=
    tester.law_trace _ (fun _ => AD81.choi_channel hγ) B hB
  have hzero : Set.Ico (0 : ℝ) 1 ⊆ {γ | F γ = 0} := by
    intro γ hγ
    have hc := hconc γ ⟨hγ.1, hγ.2.le⟩
    have hs : 0 < Real.sqrt (1-γ) := Real.sqrt_pos.2 (sub_pos.2 hγ.2)
    have hn : ∀ᵐ ω ∂(μ γ), b ω ≠ 0 := hc.mono (fun ω hω => hω.trans_ne hs.ne')
    have hmass0 : μ γ B = 0 := by
      simpa [B] using ae_iff.mp hn
    simpa [hmass0] using (htrace γ ⟨hγ.1, hγ.2.le⟩).symm
  have hclosed : IsClosed {γ | F γ = 0} := isClosed_eq hF continuous_const
  have hcl : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [closure_Ico (by norm_num)]
    exact hone
  have hF0 : F 1 = 0 := hclosed.closure_subset (closure_mono hzero hcl)
  have hF1 : F 1 = 1 := by simpa [hmass1] using (htrace 1 hone).symm
  exact zero_ne_one (hF0.symm.trans hF1)
