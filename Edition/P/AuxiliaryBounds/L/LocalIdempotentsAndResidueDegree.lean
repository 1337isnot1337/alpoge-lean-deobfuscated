/- Reading edition
Bounds counts of places above a prime by residue degree, constructs local idempotents and
subspaces at prime ideals, and relates local tau values to global map defects.
-/

module
public import P.AuxiliaryBounds.U.UnramifiedEmbeddingGridReduction
public import P.ZeroEstimates.P.PrimeIdempotentRelativeSumBound
public import P.AuxiliaryBounds.S.ScalarStableSubobjectDescent
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_filter_prime_le_residueDegreeLog (P : Nat.Primes) (s : Finset (Place2 L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.kernelIdeal2 = 𝔓)).card ≤ residueDegree2 L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.kernelIdeal2 = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨hPZeroProp, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ hPZeroProp
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (algClosureZMod P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.kernelIdeal2 = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [setOf_ker_eq_range_iterateFrobenius (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := ker_isMaximal_and_liesOver_prime (L := L) (P₀ : ℕ) ι₀
  have h3 : residueDegree2 L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold residueDegree2
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem natCast_mem_embeddingPrime (P : Nat.Primes) (p : Place2 L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.kernelIdeal2 := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact natCast_mem_ker ι

theorem residueDegreeLog_mul_tau_eq_rel (p : Place2 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (residueDegree2 L p.1.P p.1.kernelIdeal2 : ℝ≥0∞) * (h.embeddingGridGeometry p).tau2 t S =
      (h.A.pl p.1.P).T.rel (h.A.placeImage p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.embeddingPrimeData p).u κ')
        (regMap (h.A.pl p.1.P).T h.ω t (h.A.placeImage p.1.P (h.e κ S)) ⊓ (h.embeddingPrimeData p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.isPadicScaling p.1.P := h.isPadicScaling_place p.1.P
  have hB := (h.A.pure2 p.1.P (h.e κ S)).1
  have hBs := h.scalarStable_frobeniusLift p.1.P S
  have key : (h.embeddingGridGeometry p).tau2 t S = (h.embeddingPrimeData p).placeData.T'.rel (h.liftSub p (h.embeddingPrimeData p).placeData (S.map (toF t)))
      ((h.embeddingPrimeData p).placeData.iso κ' ((((h.embeddingPrimeData p).placeData.iso κ).symm (h.liftSub p (h.embeddingPrimeData p).placeData S)).map t)) := rfl
  rw [key, ← (h.embeddingPrimeData p).placeData.mapInter, (h.embeddingPrimeData p).placeData.mapActLeft,
    h.j_lift_sub_eq_of_idempotents p (h.embeddingPrimeData p).placeData (h.embeddingPrimeData p).ε (h.embeddingPrimeData p).hε (h.embeddingPrimeData p).hkAux4 (h.embeddingPrimeData p).hε0
      (h.embeddingPrimeData p).hu (h.embeddingPrimeData p).hu' (h.embeddingPrimeData p).hcard,
    h.j_lift_sub_eq_of_idempotents p (h.embeddingPrimeData p).placeData (h.embeddingPrimeData p).ε (h.embeddingPrimeData p).hε (h.embeddingPrimeData p).hkAux4 (h.embeddingPrimeData p).hε0
      (h.embeddingPrimeData p).hu (h.embeddingPrimeData p).hu' (h.embeddingPrimeData p).hcard,
    regMap_inf_idempotent _ _ hT (h.embeddingPrimeData p).hε (h.embeddingPrimeData p).hu (h.embeddingPrimeData p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def localIdempotent (P : Nat.Primes) (hP : Good L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if hPMem2 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := hPMem2.1
    (h.placeDataOfPrime hP 𝔓 hPMem2.2).ε
  else fun _ => 0

open Classical in
def localSubspace (P : Nat.Primes) (hP : Good L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if hPMem2 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := hPMem2.1
    (h.placeDataOfPrime hP 𝔓 hPMem2.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem localIdempotent_spec (P : Nat.Primes) (hP : Good L P) (𝔓 : Ideal (𝓞 L))
    (hPMem2 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    IsApproxIdempotentSeq P (h.localIdempotent P hP 𝔓) ∧ (∀ N : ℕ, h.localIdempotent P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.localIdempotent P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      IsIdempotentFamily2 (h.A.pl P).T h.ω (h.localIdempotent P hP 𝔓) (h.localSubspace P hP 𝔓) := by
  haveI := hPMem2.1
  unfold localIdempotent localSubspace
  rw [dif_pos hPMem2, dif_pos hPMem2]
  exact ⟨(h.placeDataOfPrime hP 𝔓 hPMem2.2).hε, (h.placeDataOfPrime hP 𝔓 hPMem2.2).hkAux4, (h.placeDataOfPrime hP 𝔓 hPMem2.2).hε0,
    (h.placeDataOfPrime hP 𝔓 hPMem2.2).hu⟩

theorem residueDegreeLog_mul_tau_eq_rel_local (P : Nat.Primes) (hP : Good L P) (𝔓 : Ideal (𝓞 L)) (p : Place2 L) (hp : p.1.P = P)
    (hk : p.1.kernelIdeal2 = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (residueDegree2 L P 𝔓 : ℝ≥0∞) * (h.embeddingGridGeometry p).tau2 t S =
      (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
        (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.residueDegreeLog_mul_tau_eq_rel ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have hPMem2 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, natCast_mem_ker ι⟩
  unfold localSubspace
  rw [dif_pos hPMem2]
  rfl

theorem sum_tau_le_localMapDefect (P : Nat.Primes) (s : Finset (Place2 L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.embeddingGridGeometry p).tau2 t S ≤ h.A.localMapDefect P (reg2 h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : Good L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.isPadicScaling P := h.isPadicScaling_place P
  have hB := (h.A.pure2 P (h.e κ S)).1
  have hBs := h.scalarStable_frobeniusLift P S
  have hX := (h.A.pure2 P (h.e κ' (S.map (toF t)))).1
  have hXs := h.scalarStable_frobeniusLift P (S.map (toF t))
  have hY : regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.mapMem _ _ hB.1
  have hAtT := scalarStable_matrixMap t hBs
  have hLiftLePow : regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (SubmoduleModel.Sub.map_mono2 _ hB.2.1).trans (pow_map_int_matrix_le _)
  have key : h.A.localMapDefect P (reg2 h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.placeImage P (h.e κ' (S.map (toF t)))) (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S))) := by
    unfold ArithmeticModel.localMapDefect regMap
    rw [h.e_map_toF]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : Place2 L => p.1.kernelIdeal2), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 hPMem2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hPMem2
    exact ⟨embeddingPrime_isPrime p, natCast_mem_embeddingPrime P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.embeddingGridGeometry p).tau2 t S
      = ∑ 𝔓 ∈ s.image (fun p : Place2 L => p.1.kernelIdeal2), ∑ p ∈ s with p.1.kernelIdeal2 = 𝔓, (h.embeddingGridGeometry p).tau2 t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : Place2 L => p.1.kernelIdeal2)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : Place2 L => p.1.kernelIdeal2),
          (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
            (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 hPMem2 => ?_
        haveI := (hs' 𝔓 hPMem2).1
        have hTermPos : 0 < residueDegree2 L P 𝔓 := (residueDegree_pos_and_card_quotient 𝔓 (hs' 𝔓 hPMem2).2).1
        have hF : ∀ p ∈ s.filter (fun p : Place2 L => p.1.kernelIdeal2 = 𝔓),
            (residueDegree2 L P 𝔓 : ℝ≥0∞) * (h.embeddingGridGeometry p).tau2 t S =
              (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
                (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.residueDegreeLog_mul_tau_eq_rel_local P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := card_filter_prime_le_residueDegreeLog P s hs 𝔓
        have h0 : (residueDegree2 L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hTermPos.ne'
        have htop : (residueDegree2 L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (residueDegree2 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.kernelIdeal2 = 𝔓, (h.embeddingGridGeometry p).tau2 t S ≤
            (residueDegree2 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
              (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.kernelIdeal2 = 𝔓, (h.embeddingGridGeometry p).tau2 t S
            = (residueDegree2 L P 𝔓 : ℝ≥0∞)⁻¹ * ((residueDegree2 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.kernelIdeal2 = 𝔓, (h.embeddingGridGeometry p).tau2 t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (residueDegree2 L P 𝔓 : ℝ≥0∞)⁻¹ * ((residueDegree2 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
                (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.placeImage P (h.e κ' (S.map (toF t))) ⊓ h.localSubspace P hP 𝔓 κ')
                (regMap (h.A.pl P).T h.ω t (h.A.placeImage P (h.e κ S)) ⊓ h.localSubspace P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        sum_rel_inf_idempotentFamily_le _ _ hT (fun N a ha => mem_span_prime_pow_of_mem_primes_pow hP N a ha) _ hs' (h.localIdempotent P hP)
          (fun 𝔓 hPMem2 => (h.localIdempotent_spec P hP 𝔓 (hs' 𝔓 hPMem2)).1)
          (fun 𝔓 hPMem2 => (h.localIdempotent_spec P hP 𝔓 (hs' 𝔓 hPMem2)).2.1)
          (fun 𝔓 hPMem2 => (h.localIdempotent_spec P hP 𝔓 (hs' 𝔓 hPMem2)).2.2.1) (h.localSubspace P hP)
          (fun 𝔓 hPMem2 => (h.localIdempotent_spec P hP 𝔓 (hs' 𝔓 hPMem2)).2.2.2) _ _ hX.1 hXs hX.2.1 hY hAtT hLiftLePow

end Ext

end ZeroEstimates.Field
