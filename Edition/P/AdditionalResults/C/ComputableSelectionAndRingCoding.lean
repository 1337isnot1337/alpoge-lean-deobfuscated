/- Reading edition
Proves a computable selection principle, constructs computable algebraic arithmetic from a
decidable multiplication-plus-addition relation, and obtains ring homomorphisms from
eventual ultrafilter identities.
-/

import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

namespace Computable2.PadicFormulaComputability

open tailComplementSum Filter

theorem exists_decidable_selection_of_consistency {A Q : Type} [Primcodable A] [Primcodable Q] [Inhabited Q] {G : A → Prop}
    {X : ∀ a, G a → Type} (T : ∀ a h, Q → X a h → Prop) (h0 : ∀ a h, Nonempty (X a h))
    (hcon : ComputablePred fun z : A × List (Q × Bool) =>
      ∃ h, ∃ x : X z.1 h, ∀ q ∈ z.2, (T z.1 h q.1 x ↔ q.2 = true))
    (hlim : ∀ a h (x : ℕ → X a h), ∃ y, ∀ q, ∃ᶠ n in atTop, (T a h q (x n) ↔ T a h q y)) :
    ∃ x : ∀ a h, X a h, ComputablePred fun z : A × Q => ∃ h, T z.1 h z.2 (x z.1 h) := by
  classical
  obtain ⟨c, hc, hc'⟩ := ComputablePred.computable_iff.1 hcon
  replace hc' : ∀ a L, (∃ h, ∃ x : X a h, ∀ q ∈ L, (T a h q.1 x ↔ q.2 = true)) ↔
      c (a, L) = true := fun a L => iff_of_eq (congrFun hc' (a, L))
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℕ → Q, Computable d ∧ ∀ q, d (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  obtain ⟨s, hs, s0, s1⟩ : ∃ s : A × ℕ → List (Q × Bool), Computable s ∧ (∀ a, s (a, 0) = []) ∧
      ∀ a n, s (a, n + 1) = (d n, c (a, (d n, true) :: s (a, n))) :: s (a, n) :=
    ⟨fun z => (List.range z.2).foldl (fun L n => (d n, c (z.1, (d n, true) :: L)) :: L) [],
      by fun_prop, fun _ => rfl, fun a n => by simp [List.range_succ]⟩
  have inv : ∀ a h n, ∃ x : X a h, ∀ q ∈ s (a, n), (T a h q.1 x ↔ q.2 = true) := by
    intro a h n
    induction n with
    | zero => exact ⟨(h0 a h).some, by simp [s0]⟩
    | succ n ih =>
      rw [s1]
      cases hb : c (a, (d n, true) :: s (a, n)) with
      | true => exact ((hc' _ _).2 hb).2
      | false =>
        obtain ⟨x, hx⟩ := ih
        refine ⟨x, List.forall_mem_cons.2 ⟨iff_of_false (fun ht => ?_) (by simp), hx⟩⟩
        have := (hc' a ((d n, true) :: s (a, n))).1
          ⟨h, x, List.forall_mem_cons.2 ⟨iff_of_true ht rfl, hx⟩⟩
        simp [hb] at this
  choose x hx using inv
  choose y hy using fun a h => hlim a h (x a h)
  have mono : ∀ a n m, n + 1 ≤ m → (d n, c (a, (d n, true) :: s (a, n))) ∈ s (a, m) := by
    intro a n m hm
    induction hm with
    | refl => rw [s1]; exact List.mem_cons_self
    | step _ ih => rw [s1]; exact List.mem_cons_of_mem _ ih
  have key : ∀ a h q, T a h q (y a h) ↔
      c (a, (q, true) :: s (a, Encodable.encode q)) = true := by
    intro a h q
    obtain ⟨m, h1, h2⟩ := frequently_atTop.1 (hy a h q) (Encodable.encode q + 1)
    have := hx a h m _ (mono a _ m h1)
    rw [hd'] at this
    exact h2.symm.trans this
  have hf : Computable fun z : A × Q => c (z.1, (z.2, true) :: s (z.1, Encodable.encode z.2)) := by
    fun_prop
  refine ⟨y, (pred_eq hf (const true)).of_eq fun z => ⟨fun h => ?_, fun ⟨h, ht⟩ => (key _ h _).1 ht⟩⟩
  obtain ⟨g, -⟩ := (hc' _ _).2 h
  exact ⟨g, (key _ g _).2 h⟩

theorem exists_computable_ring_of_mul_add {ν : ℕ → AlgNumbers} (hν : Function.Surjective ν)
    (h : ComputablePred fun q : Fin 4 → ℕ => ν (q 0) * ν (q 1) + ν (q 2) = ν (q 3)) :
    ∃ _ : Primcodable AlgNumbers, ComputableArith := by
  classical
  have h4 : ∀ {A : Type} [Primcodable A] {a b c d : A → ℕ}, Computable a → Computable b →
      Computable c → Computable d → ComputablePred fun x => ν (a x) * ν (b x) + ν (c x) = ν (d x) :=
    fun {A} _ {a b c d} ha hb hc hd => pred_comp h (g := fun x i => ![a, b, c, d] i x)
      (computable_fin_pi fun i => by fin_cases i <;> assumption)
  obtain ⟨o, ho⟩ := hν 0
  let p : ℕ → Prop := fun n => ∀ m ∈ List.range n, ¬ ν m = ν n
  have hp : ComputablePred p :=
    pred_forall_mem_list (r := fun n m => ¬ ν m = ν n)
      (((h4 (const o) (const o) Computable.snd Computable.fst).of_eq fun x => by simp [ho]).not)
      (by fun_prop)
  have hsur : ∀ z, ∃ n, p n ∧ ν n = z := fun z =>
    ⟨Nat.find (hν z), fun m hm h1 => Nat.find_min (hν z) (List.mem_range.1 hm)
      (h1.trans (Nat.find_spec (hν z))), Nat.find_spec (hν z)⟩
  have hinf : Set.Infinite {n | p n} :=
    Set.Infinite.of_image ν (Set.infinite_univ.mono fun z _ => hsur z)
  have hCountComputable : Computable fun n => Nat.count p n :=
    (list_length2 (list_filter (computable_list_range4 id') (h := fun _ m => decide (p m))
      (hp.decide.comp Computable.snd))).of_eq fun n => by
        rw [Nat.count, List.countP_eq_length_filter]
  obtain ⟨g, hg, hg'⟩ := exists_computable_choice (r := fun k n : ℕ => p n ∧ Nat.count p n = k)
    (pred_and (pred_comp hp Computable.snd) (pred_eq (hCountComputable.comp Computable.snd) Computable.fst))
    fun k => ⟨Nat.nth p k, Nat.nth_mem_of_infinite hinf k, Nat.count_nth_of_infinite hinf k⟩
  have hbij : Function.Bijective fun k => ν (g k) := by
    constructor
    · intro k k' h1
      rw [← (hg' k).2, ← (hg' k').2]
      congr 1
      rcases lt_trichotomy (g k) (g k') with h2 | h2 | h2
      · exact ((hg' k').1 _ (List.mem_range.2 h2) h1).elim
      · exact h2
      · exact ((hg' k).1 _ (List.mem_range.2 h2) h1.symm).elim
    · intro z
      obtain ⟨n, h1, rfl⟩ := hsur z
      exact ⟨Nat.count p n, congrArg ν (Nat.count_injective (hg' _).1 h1 (hg' _).2)⟩
  let E := (Equiv.ofBijective _ hbij).symm
  let _ : Primcodable AlgNumbers := Primcodable.ofEquiv ℕ E
  have hE : Computable fun z => g (E z) := hg.comp (Primrec.of_equiv (e := E)).to_comp
  have hLeftInv : ∀ z, ν (g (E z)) = z := E.symm_apply_apply
  obtain ⟨F, hF, hF'⟩ := exists_computable_choice (r := fun (x : AlgNumbers × AlgNumbers × AlgNumbers) (w : AlgNumbers) =>
      x.1 * x.2.1 + x.2.2 = w)
    ((h4 (hE.comp (toPaired Computable.fst)) (hE.comp (toPaired (snd Computable.fst)))
      (hE.comp (snd (snd Computable.fst))) (hE.comp Computable.snd)).of_eq fun x => by
        simp only [hLeftInv]) fun x => ⟨_, rfl⟩
  exact ⟨inferInstance, (hF.comp ((const 1).pair id')).of_eq fun x => by simp [← hF'],
    (hF.comp (Computable.fst.pair (Computable.snd.pair (const 0)))).of_eq fun x => by simp [← hF']⟩

open Polynomial in
theorem exists_ringHom_eventually_eq {ι Ω : Type} [Field Ω] [CharZero Ω] (U : Ultrafilter ι) (w : ι → AlgNumbers → Ω)
    (h1 : ∀ᶠ i in U, w i 1 = 1) (ha : ∀ a b, ∀ᶠ i in U, w i (a + b) = w i a + w i b)
    (hm : ∀ a b, ∀ᶠ i in U, w i (a * b) = w i a * w i b) :
    ∃ e : AlgNumbers →+* Ω, ∀ z, ∀ᶠ i in U, w i z = e z := by
  have ev : ∀ {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (z : R) (g : ℤ[X]),
      ψ (g.eval₂ (Int.castRingHom R) z) = g.eval₂ (Int.castRingHom S) (ψ z) := by
    intro R S _ _ ψ z g
    rw [hom_eval₂, RingHom.ext_int (ψ.comp _) (Int.castRingHom S)]
  let φ : AlgNumbers →+* Germ (U : Filter ι) Ω := RingHom.mk'
    ⟨⟨fun z => Germ.coeRingHom _ fun i => w i z, Germ.coe_eq.2 h1⟩, fun a b => Germ.coe_eq.2 (hm a b)⟩
    fun a b => Germ.coe_eq.2 (ha a b)
  have : ∀ z, ∃ c, ∀ᶠ i in U, w i z = c := by
    intro z
    obtain ⟨g, hgNeZero, hg⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ AlgNumbers) (Int.castRingHom AlgNumbers)] at hg
    have h2 := (ev φ z g).trans (ev (Germ.coeRingHom (U : Filter ι)) (fun i => w i z) g).symm
    rw [hg, map_zero] at h2
    have h3 : ∀ᶠ i in U, ∃ c ∈ {c | (g.map (Int.castRingHom Ω)).IsRoot c}, w i z = c := by
      filter_upwards [Germ.coe_eq.1 h2] with i hi
      refine ⟨_, ?_, rfl⟩
      rw [IsRoot, eval_map]
      exact (hi.trans (ev (Pi.evalRingHom (fun _ => Ω) i) _ g)).symm
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_setOfPred_isRoot
      ((Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int).2 hgNeZero))).1 h3
    exact ⟨c, hc⟩
  choose e he using this
  refine ⟨RingHom.mk' ⟨⟨e, ?_⟩, fun a b => ?_⟩ fun a b => ?_, he⟩
  · obtain ⟨i, h2, h3⟩ := (h1.and (he 1)).exists
    exact h3.symm.trans h2
  · obtain ⟨i, h2, h3, h4, h5⟩ := ((hm a b).and ((he a).and ((he b).and (he (a * b))))).exists
    simp only [← h3, ← h4, ← h5, h2]
  · obtain ⟨i, h2, h3, h4, h5⟩ := ((ha a b).and ((he a).and ((he b).and (he (a + b))))).exists
    show e (a + b) = e a + e b
    simp only [← h3, ← h4, ← h5, h2]

end Computable2.PadicFormulaComputability
