import PricePureRows
import PriceJetGraph

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  [Fintype J] [LinearOrder J] (s : Jets.Slot p K)
  (q : α → ℕ) (d : J → ℕ) (z : α → 𝓞 K)
  (R : α → β → K) (Y : γ → β → 𝓞 K) (a : α → γ)
  (Z : J → β → 𝓞 K)
  {C : Matrix α J K} {x : J → α → K} (w : J → β → K)

set_option maxHeartbeats 1000000 in
theorem jet_pure_cut (k : J → 𝓞 K) (hk : ∀ i, (k i:K) ≠ 0) (N : ℕ) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y (a i) k:K) = (z i:K) * R i k)
    (he : ∀ j b, (k j:K)*(∑ i, x j i * R i b) = (Z j b:K) + (k j:K)*w j b) :
    ∃ lag : J → ℝ, ∀ {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (D : Band) (U : ℝ) (t v : J → ℝ) (δ : γ ⊕ β → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet K)), s.1 ≤ b.shifts →
      2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      gridTap I (p.val^b.n) Y δ ≤ A →
      (∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
        (literalRow T (modForm _ (rightPad (α:=γ) (Z i))).toAddMonoidHom) ≤ A) →
      (∀ j i, v j ≤ δ (.inl (a i))) →
      (∀ j i, w j i ≠ 0 → v j ≤ δ (.inr i)) →
      (pile T I q (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β)) s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) +
           (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  let B := fun k : β => pureMatrix Y (.inr k)
  let X := fun i => rightPad (α:=γ) (R i)
  let V := fun i => rightPad (α:=γ) (Y (a i))
  let E := fun j => rightPad (α:=γ) (Z j)
  have hl' (i k) : (V i k:K) = (z i:K)*X i k := by
    cases k with
    | inl _ => simp [V,X,rightPad]
    | inr k => exact hl i k
  have he' (j b) : (k j:K)*(∑ i, x j i * X i b) = (E j b:K) + (k j:K)*∑ i, w j i * (B i b:K) := by
    cases b with
    | inl _ => simp [E,X,B,grid_identity,rightPad]
    | inr k =>
      simp only [E,X,B,grid_identity,rightPad,Sum.elim_inr]
      rw [he,Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi.symm]
        simp
      · simp
  obtain ⟨lag,h⟩ := jet_graph_cut (L:=L) s q d z X V B E w k hk N hq hd f hf hx hz hl' he'
  refine ⟨lag,?_⟩
  intro b P T I D U t v δ A hs hn hU hb ht hh hA hZ hY hB
  refine h T I A (fun i => LinearMap.proj (Sum.inl (a i) : γ ⊕ β))
    D U t v hs hn hU hb ht hh hZ ?_ ?_
  · exact fun j i => (grid_diff I _ Y δ (a i) (hY j i)).trans hA
  · exact fun j i hi => (reads_row I _ univ (pureMatrix Y) δ (mem_univ (Sum.inr i : γ ⊕ β)) (hB j i hi)).trans hA

end
end Erdos137.Price
#print axioms Erdos137.Price.jet_pure_cut
