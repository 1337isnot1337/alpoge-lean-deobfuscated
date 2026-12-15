/- Reading edition
Defines finite data controlling the valuation orders and Galois behaviour of polynomial
expressions in algebraically independent elements. Proves that such lifts exist for every
finite set of nonzero polynomial values, by induction on variables.
-/

import P.PureShimura.I.IntegralHullTranscendence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.IsNoetherNormal
open Siegel2.FrobeniusProjectiveFiltration PureShimura2.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def WittMultiIndex (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure KernelTestBounds (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  hOneLeZ2 : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  hNPos4 : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → WittMultiIndex j 𝒪 z (a ψ) ψ
  hLeMul3 : ∀ ψ ∈ Ψ, ∀ c, WittMultiIndex j 𝒪 z c ψ → WittMultiIndex j 𝒪 z (a ψ) ψ
  hProdLe23 : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ inertiaSubgroup5 O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → WittMultiIndex j 𝒪 z (a ψ) ψ
def IteratedContraction (x t : Fin n → K) (Ψ diffSet B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ diffSet, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure AuxiliaryBounds (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  exists_iterated_contraction : IteratedContraction x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, KernelTestBounds j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, WittMultiIndex j 𝒪 z (a ψ) ψ
def polynomialGrowthLiftSubring (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ integralHull x) ∧
  (∀ b ∈ B, b ∈ integralHull x) ∧ ∀ a, ∃ t, AuxiliaryBounds x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem KernelTestBounds.mono (c : KernelTestBounds j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (hPos13 : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : KernelTestBounds j 𝒪 z A N' a t' Φ :=
  ⟨c.hOneLeZ2, fun O o => inv_cast_mem_of_dvd (c.hNPos4 O o) hPos13 d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.hLeMul3 ψ (s m), fun ψ m ψ' m' k => c.hProdLe23 ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem det_ratio_mem (H : ∀ F, F ≠ 0 → polynomialGrowthLiftSubring x {intPolyEval x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ integralHull x) : polynomialGrowthLiftSubring x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, hFirstFamily, hF⟩ := exists_common_numerator (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, hPos13, hΨ, hB, H⟩ := H F hFirstFamily
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ integralHull x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (intPolyEval x F / ·) _, b ∈ integralHull x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, hPos13, h1, h2, fun a => (H a).imp fun t slotDegree => ?_⟩
  have sp : IteratedContraction x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (intPolyEval x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, hPsiMem18, e⟩ := slotDegree.exists_iterated_contraction L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ hPsiMem18, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (slotDegree.mem i), slotDegree.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := slotDegree.ord L j 𝒪 z A (c.mono hPos13 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ integralHull x, j b ∈ O := fun O o b hb => mem_integral_hull_iff.1 hb (O.comap j) (slotDegree.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.hOneLeZ2 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.hNPos4 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o hOneLeZ2 g hgCond fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mul_lt_one_of_le_one2 (valuation_le_one_of_mem4 (az O o b (h2 b hb))) (hgCond _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, hOneLeZ2, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (intPolyEval x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_one_of_mem4 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem polynomialGrowthLift_zero (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (hFirstFamily : F ≠ 0) : polynomialGrowthLiftSubring x {intPolyEval x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 hFirstFamily
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.hLeMul3 ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact valuation_eq_one_of_dvd2 (k.hNPos4 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem multiset_prod2 (S : Multiset K) (h : ∀ q ∈ S, WittMultiIndex j 𝒪 z (a q) q) : WittMultiIndex j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem exists_cons_forall_iff (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem mem_iff_of_sub_mem {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem polynomialGrowthLift_succ (sh : ShearToMonicLeadingTerm) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ integralHull x) → polynomialGrowthLiftSubring x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (hFirstFamily : F ≠ 0) : polynomialGrowthLiftSubring x {intPolyEval x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, hPos13, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := exists_reduction_one_variable sh hx hFirstFamily
  have az : ∀ b ∈ integralHull x', b ∈ integralHull x := fun b h => mem_integral_hull_iff.2 fun O o => mem_integral_hull_iff.1 h O fun i => mem_integral_hull_iff.1 (a1 i) O o
  have hxAlgIndependent : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := exists_cons_forall_iff y x'
    obtain ⟨b, c⟩ := (h (· ∈ integralClosureSubring T)).1 (var_mem_rational_hull T)
    exact (algebraicIndependent_of_integral_closure hx (hA (integralClosureSubring T) c b (by simpa using rat_mem_rational_hull T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, hBPos, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) hxAlgIndependent
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have hEqOrDiffMem : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (intPolyEval x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (intPolyEval x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have hProdPos := mul_pos hPos13 hBPos
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, hProdPos, (cs _).2 ⟨⟨(has_small_quotient_adjoin hx).discriminant_ne_zero_of_adjoint hFirstFamily, aeval_mem _ (var_mem_integral_hull x) F⟩,
    fun p m => (hP p m).imp_right fun h => (mem_iff_of_sub_mem (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, slotDegree⟩ := H a
  obtain ⟨p, mp, hpMax⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := exists_cons_forall_iff p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (slotDegree.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := slotDegree.int O o' (inv_cast_mem_of_dvd h hProdPos (dvd_mul_left _ _))
    exact hA O.toSubring this ((mem_iff_of_sub_mem (S := O.toSubring) (mem_integral_hull_iff.1 (hP p mp).2 O this)).1 o)
      (inv_cast_mem_of_dvd (A := O) h hProdPos (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (slotDegree.exists_iterated_contraction L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have hIotaFixesP : ∀ q ∈ P, ι (j q) = j q := fun q m => (hEqOrDiffMem q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (mem_iff_of_sub_mem (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have hEqLocus := hA (((ι : L →+* L).comp j).eqLocus j) f2 (hIotaFixesP y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_mem _ hEqLocus F, hIotaFixesP, f1⟩, hEqLocus⟩
  have M := slotDegree.ord L j 𝒪 z A (c.mono hProdPos (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have hAllP : ∀ q ∈ P, WittMultiIndex j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o) (hpMax q m))
    obtain e | d := hEqOrDiffMem q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o)
      (c.hProdLe23 q (s1 q m) p (s1 p mp) (s2 _ d) (hpMax q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => WittMultiIndex j 𝒪 z (a ψ) ψ).2 ⟨c.hLeMul3 _ s0 (S.map a).sum fun O o => ?_, hAllP, M⟩
  have h := inv_cast_mem_of_dvd (c.hNPos4 O o) hProdPos (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, valuation_eq_one_of_dvd2 h hPos13 d1, valuation_eq_one_of_dvd2 h hPos13 d2, one_pow, one_mul] at this
  exact this.trans (multiset_prod2 S (fun q m => hAllP q (hS q m)) O o)

theorem polynomialGrowthLift_of_algebraicIndependent (sh : ShearToMonicLeadingTerm) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ integralHull x) → polynomialGrowthLiftSubring x Φ := by
  induction n with
  | zero => exact fun x _ _ => det_ratio_mem (polynomialGrowthLift_zero x)
  | succ n ih => exact fun _ _ h => det_ratio_mem (polynomialGrowthLift_succ sh ih h)

end PureShimura2.H.IsNoetherNormal
