import ScalarFrameCarryTerms
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Terms
variable {I J : Type} [Fintype I] [Fintype J] (p : Terms I) (q : Terms J) {n : ℕ}

def join : Terms (I × J) where
  degree := fun z => p.degree z.1 + q.degree z.2
  tail := fun z => p.tail z.1 || q.tail z.2

def Short (n : ℕ) := ∀ i, p.tail i = false → p.degree i < n

omit [Fintype I] [Fintype J] in
theorem short_join (hp : p.Short n) (hq : q.Short n) : (p.join q).Short (2*n) := by
  rintro ⟨i,j⟩ h
  simp [join] at h ⊢
  have hi := hp i h.1
  have hj := hq j h.2
  omega

theorem product (x : I → R) (y : J → R) (T : R) :
    (p.join q).total T (fun z => x z.1 * y z.2) = p.total T x * q.total T y := by
  simp only [total,join,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,pow_add]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem collect (hp : p.Short n) (f : ℕ → I → F) :
    ∑ k : Fin n, ∑ i ∈ p.kept k.val, f k.val i =
      ∑ i, if p.tail i = false then f (p.degree i) i else 0 := by
  simp only [kept,Finset.sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : p.tail i = false
  · rw [Fintype.sum_eq_single (⟨p.degree i,hp i h⟩ : Fin n)]
    · simp [h]
    intro k hk
    have hn : p.degree i ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [hn]
  simp [h]

def packet (n : ℕ) (x : I → F) (k : Fin n) := p.coeff k.val x

theorem convolve_join (hp : p.Short n) (hq : q.Short n) (x : I → F) (y : J → F) :
    convolve (p.packet n x) (q.packet n y) =
      (p.join q).packet (2*n) (fun z => x z.1 * y z.2) := by
  funext r
  let f := fun (k l : ℕ) (i : I) (j : J) => if k+l = r.val then x i*y j else 0
  change (∑ k : Fin n, ∑ l : Fin n, if k.val + l.val = r.val then
    (p.packet n x k) * (q.packet n y l) else 0) = _
  have h : ∀ k l : Fin n, (if k.val + l.val = r.val then
      (p.packet n x k) * (q.packet n y l) else 0) =
      ∑ i ∈ p.kept k.val, ∑ j ∈ q.kept l.val, f k.val l.val i j := by
    intro k l
    by_cases e : k.val+l.val = r.val <;>
      simp [e,f,packet,coeff,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  simp only [h]
  have h1 : ∀ k : Fin n,
      ∑ l : Fin n, ∑ i ∈ p.kept k.val, ∑ j ∈ q.kept l.val, f k.val l.val i j =
      ∑ i ∈ p.kept k.val, ∑ j, if q.tail j = false then f k.val (q.degree j) i j else 0 := by
    intro k
    rw [sum_comm]
    exact sum_congr rfl fun i _ => q.collect hq (fun l j => f k.val l i j)
  simp only [h1]
  rw [p.collect hp (fun k i => ∑ j, if q.tail j = false then f k (q.degree j) i j else 0)]
  rw [packet,coeff,kept,Finset.sum_filter,Fintype.sum_prod_type]
  dsimp [join]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p.tail i = false
  · simp only [hi,ite_true]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q.tail j = false <;> simp [f,hj]
  simp [hi]
end Terms

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
