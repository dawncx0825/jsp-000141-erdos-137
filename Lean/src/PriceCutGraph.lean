import PriceClear
import PriceResidual

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {α β γ J : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
  [Fintype J] [LinearOrder J] (s : Jets.Slot p K)
  (q : α → ℕ) (d : J → ℕ) (z : α → 𝓞 K)
  (R : α → β → K) (Y : α → β → 𝓞 K)
  (B : γ → β → 𝓞 K) (Z : J → β → 𝓞 K)
  {C : Matrix α J K} {x : J → α → K} (w : J → γ → K)

set_option maxHeartbeats 900000 in
theorem graph_cut (N : ℕ) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hz : ∀ i, (z i:K) ≠ 0)
    (hl : ∀ i k, (Y i k:K) = (z i:K) * R i k)
    (he : ∀ j k, ∑ i, x j i * R i k = (Z j k:K) + ∑ i, w j i * (B i k:K)) :
    ∃ lag : J → ℝ, ∀ {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
      (A : BProbe L I (fun _ => β → b.alphabet K)) (r : α → Form (b.alphabet K) β)
      (D : Band) (U : ℝ) (t v : J → ℝ), s.1 ≤ b.shifts → 2*N ≤ b.n → 0 ≤ U →
      D.hi * U ≤ b.energy → (∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U) →
      (∀ i, lag i ≤ D.lo * (v i - t i)) →
      (∀ i, readsAt I A (t i) (modForm _ (Z i))) →
      (∀ j i, readsAt I A (v j) (r i - modForm _ (Y i))) →
      (∀ j i, w j i ≠ 0 → readsAt I A (v j) (modForm _ (B i))) →
      (pile T I q r s (Strip.rect b D U)).defect A ≤
        rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) -
          ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  obtain ⟨y,c,a,hy,hc,ha,hce⟩ := clear_graph R Y z x w Z B hz hl he
  refine ⟨fun i => d i * (price (s.2 (y i:K)) / (p.val:ℝ)^s.1),?_⟩
  intro b P T I A r D U t v hs hn hU hb ht hh hZ hY hB
  choose W hw heq using fun j => residual_read I A r Y B (c j) (a j)
    ((ht j).1.trans (ht j).2.1) (hY j) (fun i hi => hB j i (ha j i hi)) (y j) (Z j) (hce j)
  refine cut_final T I A q r d c y z (fun i => modForm _ (Z i)) W t v hs hU hb
    N hn hq hd f hf hx hy hz hc ht ?_ hZ hw heq
  intro i
  rw [Prism.w,P.ev_of]
  exact hh i

end
end Erdos137.Price
#print axioms Erdos137.Price.graph_cut
