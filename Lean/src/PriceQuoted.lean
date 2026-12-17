import PriceOwnerStep
import PriceIndices
import PriceRoad

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting Erdos137.Price
open scoped Classical
noncomputable section
variable {E I X : Type} [Field E] [NumberField E] [Fintype I] {S C : I → Type}
    {N w k : ℕ} {m d : I → ℕ}
    {T D : ∀ i, ℕ → Request (S i) (C i) X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : ∀ i, Chain E (Space E N) (S i × ℕ)}
    (P : ∀ i, Cabinet (A i) (T i) (D i) B hb (m i) (d i) w k) (l : ℕ)
    (s : ∀ i, S i ⊕ X)
    (V U : Whole m k → ℕ)
    (hv : ∀ i a j, V ⟨i,a,j⟩ = Lane.inputOrder (T i a) (D i a) w k (s i) j)
    (he : ∀ i a j, U ⟨i,a,j⟩ = Lane.outputOrder (T i a) (D i a) w k (s i) j)
    (L : I → ℕ) (R : Space E N ≃ₗ[E] Space E N) (q : Fin (2*N+1) → ℕ)

def quotedRoute (f : ℕ → E) :=
  letI := reading (position m k L) (pos_injective L) (2*N+1)
  let d := Sum.elim q U
  let G := fun i => (P i).action l
  ∃ (x : Fin (2*N+1) ⊕ Whole m k → Whole m k → E),
    (∀ j, d j = 0 → x j = 0) ∧
    (∀ j, 0 < d j → First j (inspectRow G R (x j))) ∧
    ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut V d b (obsMatrix G R) (fun i => x i.val) ((f b)^2)

set_option maxHeartbeats 850000 in
include hv he in
theorem quote_price (f : ℕ → E)
    (g : pricedRoute (fun i => (P i).action l) R L V U q)
    (hf : ∀ b, 0 < b → Vol (Vol.groupCut (T:=T) (D:=D) (fun j => (P j).middle.act l)
      R s b q) (f b ^ 2)) :
    quotedRoute P l V U L R q f := by
  let _ := reading (position m k L) (pos_injective L) (2*N+1)
  let _ : LinearOrder (Vol.Channels m) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨x,y,hz,hy,hc⟩ := g
  refine ⟨x,hz,hy,fun b hb => ?_⟩
  obtain ⟨hny,cy⟩ := hc b hb
  have hh := Vol.group_vol (fun i => (P i).lanes) (fun i => (P i).middle.act l)
    R s b q V U hv he (Vol.index_change (hf b hb))
  have eq := Vol.unique (Vol.at_cut cy) hh
  refine ⟨?_,eq ▸ cy⟩
  intro hn
  rw [hn,zero_pow (by decide)] at eq
  exact pow_ne_zero 2 hny eq

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.quote_price
