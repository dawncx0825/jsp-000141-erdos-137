import PriceJetPure

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  (s : Jets.Slot p K)
  (q : α → ℕ) (d : β → ℕ) (z : α → 𝓞 K)
  (Y : γ → β → 𝓞 K) (a : α → γ)
  (Z : β → β → 𝓞 K) (k : β → 𝓞 K)
  (o : β → ℕ) (fee : ℝ)

def ByLayer (L : Series u) :=
  ∃ (N : ℕ) (lag : β → ℝ), ∀ {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (D : Band) (U : ℝ) (t v : β → ℝ) (δ : γ ⊕ β → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet K)), s.1 ≤ b.shifts →
      2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      gridTap I (p.val^b.n) Y δ ≤ A →
      (∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
        (literalRow T (modForm _ (rightPad (α:=γ) (Z i))).toAddMonoidHom) ≤ A) →
      (∀ j i, v j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → v j ≤ δ (.inr i)) →
      (pile T I q (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β)) s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * ((fee + (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1)

variable [LinearOrder β] {C : Matrix α β K} {x : β → α → K}
theorem by_layer (k₀ : ℕ) (R : α → β → K)
    (w : β → β → K) (hk : ∀ i, (k i:K) ≠ 0)
    (f : ℕ → K) (hf : ∀ j, 0 < j → f j ≠ 0)
    (hx : ∀ j, 0 < j → ExactCut q d j C (fun i => x i.val) ((f j)^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y (a i) k:K) = (z i:K) * R i k)
    (he : ∀ j b, (k j:K)*(∑ i, x j i * R i b) = (Z j b:K) + (k j:K)*w j b)
    (ho : ∀ j i, w j i ≠ 0 → o i < o j)
    (hs : ∀ N, k₀ ≤ N → (∑ j ∈ range N, price (s.2 (f (j+1)))) = fee) :
    ByLayer s q d z Y a Z k o fee L := by
  let N := max k₀ (max (univ.sup q) (univ.sup d))
  have hq (i : α) : q i ≤ N :=
    (le_sup (f:=q) (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd (i : β) : d i ≤ N :=
    (le_sup (f:=d) (mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨lag,h⟩ := jet_pure_cut (L:=L) s q d z R Y a Z w k hk N hq hd f
    (fun j _ => hf _ (Nat.succ_pos j)) (fun j _ => hx _ (Nat.succ_pos j)) hz hl he
  refine ⟨N,lag,?_⟩
  intro b P T I D U t v δ A hs' hn hU hb ht hh hA hZ hY hB
  rw [← hs N (le_max_left _ _)]
  exact h T I D U t v δ A hs' hn hU hb ht hh hA hZ hY (fun j i hi => hB j i (ho j i hi))

end
end Erdos137.Price
#print axioms Erdos137.Price.by_layer
