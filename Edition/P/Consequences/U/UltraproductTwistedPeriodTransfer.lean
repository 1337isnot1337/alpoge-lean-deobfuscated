/- Reading edition
Transfers a uniform periodicity property for subspaces stable under a twisted semilinear
action from a field to its ultrapower quotient, using eventual equality characterizations.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticPeriodReduction

open Matrix

private theorem ringHom_comp_mulVec_map_algebraMap {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem ultra_eq_iff_eventually {E : Type} [Field E] {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L]
    [Algebra E L] (g : (I → E) →ₐ[E] L) (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0)
    {a b : I → E} : g a = g b ↔ ∀ᶠ i in (𝒰 : Filter I), a i = b i := by
  rw [← sub_eq_zero, ← map_sub, hg]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem periodic_invariance_of_ultraproduct {E : Type} [Field E] [CharZero E] (σ : E ≃+* E) {n : Type} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℚ)
    (hE : ∃ j : ℕ, j ≠ 0 ∧ ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => σ (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T)
    {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L] [Algebra E L] [CharZero L]
    (g : (I → E) →ₐ[E] L) (hgs : Function.Surjective g) (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0)
    (s : L ≃+* L) (hs : ∀ a, s (g a) = g fun i => σ (a i)) :
    ∃ j : ℕ, j ≠ 0 ∧ ∀ T : Submodule L (n → L),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ L)).mulVec u) →
        ∀ v ∈ T, (fun i => s^[j] (v i)) ∈ T := by
  classical
  obtain ⟨j, hj0, hj⟩ := hE
  refine ⟨j, hj0, fun T hT => ?_⟩
  obtain ⟨m, e, he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian T)
  have hEOverT : ∀ k, e k ∈ T := fun k => he ▸ Submodule.subset_span (Set.mem_range_self k)
  have hrel : ∀ k, ∃ c : Fin m → L, (fun p => s (e k p)) = A.map (algebraMap ℚ L) *ᵥ ∑ l, c l • e l := by
    intro k
    obtain ⟨u, hu, hsu⟩ := hT (e k) (hEOverT k)
    rw [← he] at hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hu
    exact ⟨c, hsu⟩
  choose c hc using hrel
  choose ev hRealization using fun (k : Fin m) (p : n) => hgs (e k p)
  choose intCast_mulVec_eq hcSpec using fun (k l : Fin m) => hgs (c k l)
  have hx : ∀ k, (fun p => g ((∑ l, intCast_mulVec_eq k l • ev l) p)) = ∑ l, c k l • e l := by
    intro k
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hcSpec, hRealization]
  have hSigmaEv : ∀ᶠ i in (𝒰 : Filter I), ∀ k p,
      σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p) i := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun p => ?_
    refine (ultra_eq_iff_eventually 𝒰 g hg (a := fun i => σ (ev k p i))
      (b := (A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p)).1 ?_
    have hHeightBound : s (e k p) = (A.map (algebraMap ℚ L) *ᵥ ∑ l, c k l • e l) p := congrFun (hc k) p
    rw [← hs, hRealization, hHeightBound, ← hx k]
    exact (congrFun (ringHom_comp_mulVec_map_algebraMap (g : (I → E) →+* L) A (∑ l, intCast_mulVec_eq k l • ev l)) p).symm
  have hGood : ∀ i, (∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p) i) →
      ∀ k, ∃ d : Fin m → E,
        ∑ l, d l • (fun q => ev l q i) = (A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i := by
    intro i hi
    obtain ⟨f, hf⟩ : ∃ f : Fin m → n → E, f = fun k q => ev k q i := ⟨_, rfl⟩
    have hsum : ∀ k, (∑ l, intCast_mulVec_eq k l i • f l) = fun q => (∑ l, intCast_mulVec_eq k l • ev l) q i := by
      intro k
      funext q
      simp only [hf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    have hri : ∀ k, A.map (algebraMap ℚ E) *ᵥ (∑ l, intCast_mulVec_eq k l i • f l) = fun p => σ (f k p) := by
      intro k
      funext p
      have h3 : ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p) i =
          (A.map (algebraMap ℚ E) *ᵥ fun q => (∑ l, intCast_mulVec_eq k l • ev l) q i) p :=
        congrFun (ringHom_comp_mulVec_map_algebraMap (Pi.evalRingHom (fun _ : I => E) i) A (∑ l, intCast_mulVec_eq k l • ev l)) p
      rw [hsum k, ← h3, ← hi k p, hf]
    have hTi : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
        (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
      intro v hWitness
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hWitness
      refine ⟨∑ k, σ (a k) • ∑ l, intCast_mulVec_eq k l i • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
      rw [Matrix.mulVec_sum]
      funext p
      simp only [Matrix.mulVec_smul, hri, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    intro k
    have hk := hj _ hTi (f k) (Submodule.subset_span (Set.mem_range_self k))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hk
    exact ⟨d, by simpa only [hf] using hd⟩
  have hD : ∀ i k, ∃ d : Fin m → E,
      (∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p) i) →
        ∑ l, d l • (fun q => ev l q i) = (A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i := by
    intro i k
    by_cases h : ∀ k p, σ (ev k p i) = ((A.map (algebraMap ℚ (I → E)) *ᵥ ∑ l, intCast_mulVec_eq k l • ev l) p) i
    · obtain ⟨d, hd⟩ := hGood i h k
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using hD
  have hAct3 : ∀ k, (A ^ j).map (algebraMap ℚ L) *ᵥ e k = ∑ l, g (fun i => D i k l) • e l := by
    intro k
    have heBound2 : e k = fun p => g (ev k p) := funext fun p => (hRealization k p).symm
    funext p
    have h1 : ((A ^ j).map (algebraMap ℚ L) *ᵥ e k) p = g (((A ^ j).map (algebraMap ℚ (I → E)) *ᵥ ev k) p) := by
      rw [heBound2]
      exact (congrFun (ringHom_comp_mulVec_map_algebraMap (g : (I → E) →+* L) (A ^ j) (ev k)) p).symm
    have h2 : (∑ l, g (fun i => D i k l) • e l) p = g ((∑ l, (fun i => D i k l) • ev l) p) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hRealization]
    rw [h1, h2, ultra_eq_iff_eventually 𝒰 g hg]
    filter_upwards [hSigmaEv] with i hi
    have h4 : (∑ l, D i k l • fun q => ev l q i) p = ((A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i) p :=
      congrFun (hD i k hi) p
    have h3 : (((A ^ j).map (algebraMap ℚ (I → E)) *ᵥ ev k) p) i =
        ((A ^ j).map (algebraMap ℚ E) *ᵥ fun q => ev k q i) p :=
      congrFun (ringHom_comp_mulVec_map_algebraMap (Pi.evalRingHom (fun _ : I => E) i) (A ^ j) (ev k)) p
    rw [h3, ← h4]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  have hinv : ∀ v ∈ T, (A ^ j).map (algebraMap ℚ L) *ᵥ v ∈ T := by
    have hle : T ≤ T.comap (Matrix.mulVecLin ((A ^ j).map (algebraMap ℚ L))) := by
      calc T = Submodule.span L (Set.range e) := he.symm
        _ ≤ _ := Submodule.span_le.2 (by
          rintro _ ⟨k, rfl⟩
          simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
          rw [hAct3 k]
          exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hEOverT l))
    exact fun v hWitness => hle hWitness
  have hPowBound8 : ∀ r : ℕ, ∀ v ∈ T, ∃ w ∈ T, (fun p => s^[r] (v p)) = (A ^ r).map (algebraMap ℚ L) *ᵥ w := by
    intro r
    induction r with
    | zero => intro v hWitness; exact ⟨v, hWitness, by simp⟩
    | succ r ih =>
      intro v hWitness
      obtain ⟨w, hw, hvw⟩ := ih v hWitness
      obtain ⟨u, hu, hwu⟩ := hT w hw
      refine ⟨u, hu, ?_⟩
      have hvw' : ∀ p, s^[r] (v p) = ((A ^ r).map (algebraMap ℚ L) *ᵥ w) p := fun p => congrFun hvw p
      have hcomm : ∀ p, s (((A ^ r).map (algebraMap ℚ L) *ᵥ w) p) =
          ((A ^ r).map (algebraMap ℚ L) *ᵥ fun p => s (w p)) p :=
        fun p => congrFun (ringHom_comp_mulVec_map_algebraMap (s : L →+* L) (A ^ r) w) p
      funext p
      rw [Function.iterate_succ_apply', hvw' p, hcomm p, hwu, Matrix.mulVec_mulVec, pow_succ, Matrix.map_mul]
  intro v hWitness
  obtain ⟨w, hw, hvw⟩ := hPowBound8 j v hWitness
  rw [hvw]
  exact hinv w hw

end ArithmeticResults.LogCotangent2.ArithmeticPeriodReduction
