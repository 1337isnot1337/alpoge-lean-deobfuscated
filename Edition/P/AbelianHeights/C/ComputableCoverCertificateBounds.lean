/- Reading edition
Uses completeness of the cover checker to select the first valid certificate by search,
then builds computable bounds on certificate length and size over all bounded candidate
systems.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
import P.AbelianHeights.P.PrimitiveRecursivePolynomialEnumeration
import P.AbelianHeights.C.CotangentRealizationRenaming

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial PolyEnumeration

open Encodable in
private theorem exists_valid_certificate_code (hcomplete : checkCover_complete) (x : ℕ × List SparsePoly) :
    ∃ k : ℕ, checkCover x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def firstCertificate (hcomplete : checkCover_complete) (x : ℕ × List SparsePoly) : CoverCertificate :=
  (decode (Nat.find (exists_valid_certificate_code hcomplete x))).getD default

private theorem checkCover_firstCertificate (hcomplete : checkCover_complete) (x : ℕ × List SparsePoly) :
    checkCover x.1 x.2 (firstCertificate hcomplete x) = true :=
  Nat.find_spec (exists_valid_certificate_code hcomplete x)

open Encodable in
private theorem computable_firstCertificate (hcomplete : checkCover_complete) (hcomp : checkCover_computable) :
    Computable (firstCertificate hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List SparsePoly) × ℕ =>
      checkCover p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (exists_valid_certificate_code hcomplete))) (Computable.const default)

private def prefixMax (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem le_prefixMax (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ prefixMax f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (prefixMax f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (le_prefixMax f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem computable_prefixMax {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => prefixMax (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def candidateAt (s i : ℕ) : ℕ × List SparsePoly := (systemCandidates s).getD i default

private theorem computable_candidateAt : Computable₂ candidateAt :=
  ((Primrec.list_getD default).comp (primrec_systemCandidates.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def maxCertificateLength (hcomplete : checkCover_complete) (s : ℕ) : ℕ :=
  prefixMax (fun i => (firstCertificate hcomplete (candidateAt s i)).1.length) (systemCandidates s).length

private def completionStageBound (hcomplete : checkCover_complete) (s : ℕ) : ℕ :=
  prefixMax (fun i => sizeBound9 (candidateAt s i).1 (firstCertificate hcomplete (candidateAt s i)))
    (systemCandidates s).length + s + 1

private theorem computable_maxCertificateLength (hcomplete : checkCover_complete)
    (hcomp : checkCover_computable) :
    Computable (maxCertificateLength hcomplete) := by
  have hf : Computable₂ fun s i => (firstCertificate hcomplete (candidateAt s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((computable_firstCertificate hcomplete hcomp).comp
      computable_candidateAt))).to₂
  have hN : Computable fun s => (systemCandidates s).length :=
    Computable.list_length.comp primrec_systemCandidates.to_comp
  exact computable_prefixMax hf hN

private theorem computable_auxiliarySizeBound (hcomplete : checkCover_complete)
    (hcomp : checkCover_computable) :
    Computable (completionStageBound hcomplete) := by
  have hf : Computable₂ fun s i =>
      sizeBound9 (candidateAt s i).1 (firstCertificate hcomplete (candidateAt s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp computable_candidateAt)
      ((computable_firstCertificate hcomplete hcomp).comp computable_candidateAt))).to₂
  have hN : Computable fun s => (systemCandidates s).length :=
    Computable.list_length.comp primrec_systemCandidates.to_comp
  have hmax := computable_prefixMax hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem is_bounded_mono {α : Type} [Fintype α] [DecidableEq α] {V : JacobianPresentation α}
    {s t : ℕ} (h : V.HasComplexityAtMost s) (hst : s ≤ t) : V.HasComplexityAtMost t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def encodeSystem {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (eKappa : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List SparsePoly :=
  List.ofFn fun j => encodePoly2 (rename eι (ρ (eKappa.symm j)))

private theorem asUnivariate_encodeSystem_get {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (eKappa : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (encodeSystem eι eKappa ρ).length) :
    ((encodeSystem eι eKappa ρ).get j).toMvPolynomial2 n =
      rename eι (ρ (eKappa.symm (Fin.cast (by simp [encodeSystem]) j))) := by
  have := List.get_ofFn (fun j => encodePoly2 (rename eι (ρ (eKappa.symm j)))) j
  rw [show (encodeSystem eι eKappa ρ).get j = _ from this, decode_encodePoly]
  rfl

private theorem encodeSystem_mem_candidates {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (eKappa : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : isBoundedPolynomialFamily ρ s) : (Fintype.card ι, encodeSystem eι eKappa ρ) ∈ systemCandidates s := by
  obtain ⟨hι, hκ, hRhoThird⟩ := hρ
  refine mem_systemCandidates hι (by simpa [encodeSystem] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine encodePoly_mem_candidates _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (hRhoThird _).1)
  · exact abs_coeff_rename_le_of_injective eι.injective (hRhoThird _).2 d

private def padFin {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem padFin_of_lt {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : padFin d f m t = f ⟨t, h⟩ := by
  simp [padFin, h]

private theorem padFin_of_not_lt {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : padFin d f m t = d := by
  simp [padFin, h]

private theorem padFin_castLE {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (hLLe8 : L ≤ m)
    (t : Fin L) : padFin d f m (Fin.castLE hLLe8 t) = f t := by
  simp [padFin]

public theorem cover_from_certificates :
    coverFromCertificates := by
  intro hBase hcomplete hcomp
  refine ⟨maxCertificateLength hcomplete, completionStageBound hcomplete, computable_maxCertificateLength hcomplete hcomp,
    computable_auxiliarySizeBound hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let eKappa : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, encodeSystem eι eKappa ρ) ∈ systemCandidates s := encodeSystem_mem_candidates eι eKappa ρ hρ
  obtain ⟨i, hi, hiEq⟩ :
      ∃ i < (systemCandidates s).length, candidateAt s i = (n, encodeSystem eι eKappa ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [candidateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := firstCertificate hcomplete (n, encodeSystem eι eKappa ρ) with hc
  have hCheckTrue : checkCover n (encodeSystem eι eKappa ρ) c = true :=
    checkCover_firstCertificate hcomplete (n, encodeSystem eι eKappa ρ)
  have hlen : c.1.length ≤ maxCertificateLength hcomplete s := by
    have := le_prefixMax (fun i => (firstCertificate hcomplete (candidateAt s i)).1.length) hi
    simpa [maxCertificateLength, hiEq] using this
  have hsize : sizeBound9 n c ≤ completionStageBound hcomplete s := by
    have := le_prefixMax
      (fun i => sizeBound9 (candidateAt s i).1 (firstCertificate hcomplete (candidateAt s i))) hi
    simp only [hiEq] at this
    rw [← hc] at this
    unfold completionStageBound
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ completionStageBound hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold completionStageBound
    omega
  obtain ⟨V, lam, hV, hlamSpec, hcover⟩ := hBase n (encodeSystem eι eKappa ρ) c hCheckTrue
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have hECastSucc : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have hELast : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have hSizeLe : ((sizeBound9 n c : ℕ) : ℤ) ≤ completionStageBound hcomplete s := by exact_mod_cast hsize
  refine ⟨padFin (JacobianPresentation.trivialRealization ι) (fun t => (V t).renameRealization E) _,
    padFin 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [padFin_of_lt _ _ _ h, padFin_of_lt _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).renameRealization_separating E h1,
        is_bounded_mono ((V _).renameRealization_isBounded E h2) hsize, fun l => (h3 _).trans hSizeLe⟩
    · rw [padFin_of_not_lt _ _ _ h, padFin_of_not_lt _ _ _ h]
      refine ⟨JacobianPresentation.trivialRealization_separating ι,
        JacobianPresentation.trivialRealization_isBounded ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [padFin_of_lt _ _ _ h]
      have hj := hlamSpec ⟨t, h⟩ (Fin.cast (by simp [encodeSystem]) (eKappa j))
      have hRename := (V ⟨t, h⟩).rename_mem_span_eqn E hj
      have hRenameEq : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((encodeSystem eι eKappa ρ).get (Fin.cast (by simp [encodeSystem]) (eKappa j))).toMvPolynomial2 n)) =
          ((V ⟨t, h⟩).renameRealization E).Δ * rename some (ρ j) := by
        rw [asUnivariate_encodeSystem_get, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have hEComp : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [hECastSucc, eι]
        rw [hEComp]
      rwa [hRenameEq] at hRename
    · rw [padFin_of_not_lt _ _ _ h]
      simp [JacobianPresentation.trivialRealization]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (encodeSystem eι eKappa ρ).length,
        aeval (x ∘ eι.symm) (((encodeSystem eι eKappa ρ).get j).toMvPolynomial2 n) = 0 := by
      intro j
      rw [asUnivariate_encodeSystem_get, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have hFunComp : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, hELast, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [hECastSucc]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [padFin_castLE _ _ hlen, padFin_castLE _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).renameRealization_eqn E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, hFunComp]
      exact h1 _
    · rw [padFin_castLE _ _ hlen, padFin_castLE _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, hFunComp]
      exact h2

end ArithmeticCore.AbelianHeights2
