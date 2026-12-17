import ScalarCost

/- Build the signed packet ledger for any real symmetric bilinear
pairing. Only self-energies of single leaves and pairings of one
leaf with a single core cell appear in the atom list. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {V J S T A : Type} [AddCommGroup V] [Module ℝ V]
  [Fintype J] [Fintype S]

def mix (v : J → V) (b : J → ℕ) := ∑ j, (b j : ℝ) • v j

theorem mix_scale (v : J → V) (b : J → ℕ) (Z : ℕ) :
    mix v (fun j => Z*b j) = (Z:ℝ) • mix v b := by
  simp only [mix,Finset.smul_sum,smul_smul,Nat.cast_mul]

theorem mix_zero (v : J → V) : mix v 0 = 0 := by simp [mix]

theorem mix_pair (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : J → V) (v : S → V)
    (b : J → ℕ) (f : S → ℕ) :
    B (mix u b) (mix v f) = ∑ j, ∑ s, ((b j:ℝ)*f s) * B (u j) (v s) := by
  simp only [mix,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

structure Cells (atom : A → T → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J S : Type) where
  symm : ∀ x y, B x y = B y x
  e : T → J → V
  v : S → V
  leaf : J → A
  pair : J → S → A
  self : ∀ t j, atom (leaf j) t = B (e t j) (e t j)
  polar : ∀ t j s, atom (pair j s) t = B (e t j) (v s)

namespace Cells
variable {atom : A → T → ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (P : Cells atom B J S)

def book : Book atom J S where
  C f := B (mix P.v f) (mix P.v f)
  W b f t := B (mix (P.e t) b + mix P.v f) (mix (P.e t) b + mix P.v f)
  leaf := P.leaf
  pair := P.pair
  cz := by simp [mix_zero]
  wz := by simp [mix_zero]
  cs Z f := by
    simp only [mix_scale,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  polar b f t := by
    simp only [mix_zero,add_zero,map_add,LinearMap.add_apply,P.polar]
    rw [P.symm (mix P.v f) (mix (P.e t) b),mix_pair B (P.e t) P.v]
    have he : ∑ j, ∑ s, 2*(b j:ℝ)*f s*B (P.e t j) (P.v s) =
        2*(∑ j, ∑ s, ((b j:ℝ)*f s)*B (P.e t j) (P.v s)) := by
      simp only [Finset.mul_sum,mul_assoc]
    rw [he]
    ring

def bound := ∑ s, ∑ z, |B (P.v s) (P.v z)|

omit [Fintype J] in
theorem bound_nonneg : 0 ≤ P.bound := by unfold bound; positivity

theorem core_bound : P.book.CoreBound P.bound := by
  intro w f hf
  change B (mix P.v f) (mix P.v f) ≤ _
  rw [mix_pair,bound,Finset.sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  rw [Finset.sum_mul]
  refine sum_le_sum (fun j _ => ?_)
  rw [mul_comm |B (P.v i) (P.v j)|]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (f i:ℝ)*f j),sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (hf i) (hf j))
      (abs_nonneg _))

theorem leaf_price (Z m : ℕ) (b : J → ℕ) (t : T) : P.book.leafCost Z m b t =
    ∑ j, (((Z:ℝ)+1)*m*b j)*B (P.e t j) (P.e t j) := by
  simp only [Book.leafCost,book,P.self]

end Cells
end
end Erdos137.Scalar.Sink
