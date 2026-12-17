import PriceLayers
import PriceCutDet

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

open Scalar
variable {α β : Type} [Fintype α] [DecidableEq α] [Finite β]
    (A : BProbe L I (fun _ => β → b.alphabet K))
    (q : α → ℕ) (r : α → Form (b.alphabet K) β)

open Erdos137.Scalar.Frame
variable {J : Type} [Fintype J] [LinearOrder J] (d : J → ℕ)
    (c : J → α → 𝓞 K) (y : J → 𝓞 K) (z : α → 𝓞 K)
    {C : Matrix α J K} {x : J → α → K}

omit [DecidableEq α] in
theorem live_mix {h : ℕ} {l : J} (hl : h ≤ d l)
    (hx : Cutting q d h C (fun i => x i.val)) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = (y j:K) * x j i) :
    mixO (fun i : Live q h => r i.val) (fun i => c l i.val) = mixO r (c l) := by
  let f (i : α) := modO (p.val ^ b.n) (c l i) • r i
  change (∑ i : Live q h, f i.val) = ∑ i, f i
  rw [← sum_subtype (p:=fun i => h ≤ q i) (univ.filter (fun i => h ≤ q i))
    (fun i => by simp) f]
  apply sum_subset (filter_subset ..)
  intro i _ hi
  have hlt : q i < h := not_le.mp fun hu => hi (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have he : (c l i:K) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (hz i)
    rw [hc,show x l i = 0 from hx.1 ⟨l,hl⟩ i hlt,mul_zero]
  have he' : c l i = 0 := Subtype.ext he
  simp [f,he']

theorem side_matrix (hs : s.1 ≤ b.shifts)
    {h : ℕ} (hd : ∀ i, 2*d i ≤ b.n) {f : K} (hf : f ≠ 0)
    (hx : ExactCut q d h C (fun i => x i.val) (f^2))
    (hy : ∀ i, (y i:K) ≠ 0) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = (y j:K) * x j i) :
    ∃ M : Matrix (Live q h) (Live q h) (𝓞 K),
      (M.det:K) ≠ 0 ∧
      (∀ k, rowJet T I s h g (mixO (fun i : Live q h => r i.val) (M k)) ≤
        pile T I d (fun l => mixO r (c l)) s g) ∧
      price (s.2 (M.det:K)) = (∑ i : Live d h, price (s.2 (y i.val:K))) + price (s.2 f) -
        ∑ i : Live q h, price (s.2 (z i.val:K)) := by
  obtain ⟨hu,e,he⟩ := hx
  obtain ⟨hn,hp⟩ := sub_price c y z s.2 e he hf hy hz hc
  refine ⟨(subRows c e).submatrix e.symm e.symm,?_,?_,?_⟩
  · rw [Matrix.det_submatrix_equiv_self]; exact hn
  · intro k
    let l := e.symm k
    have hm : (subRows c e).submatrix e.symm e.symm k =
        fun i => c l.val i.val := by funext i; simp [subRows,l]
    rw [hm,live_mix q r d c y z l.property hu hz hc]
    refine Finset.le_sup_of_le (f:=fun i => rowJet T I s (d i) g (mixO r (c i))) (mem_univ l.val) ?_
    exact pull_mono _ (jet_order T I hs (hd l.val) l.property g)
  · rw [Matrix.det_submatrix_equiv_self]; exact hp

end
end Erdos137.Price
#print axioms Erdos137.Price.side_matrix
