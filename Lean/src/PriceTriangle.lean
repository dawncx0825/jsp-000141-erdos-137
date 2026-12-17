import ScalarContact
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos137.Price
open Finset
open scoped Classical
noncomputable section

theorem triangle (D : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (D+1), ∑ j ∈ range (D+1), if j < i then f j (i-j) else 0) =
      ∑ k ∈ range D, ∑ s ∈ range (D+1-(k+1)), f s (k+1) := by
  rw [← sum_product',← sum_filter,sum_sigma']
  symm
  refine sum_bij (fun z _ => (z.2+(z.1+1),z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k,s⟩ hs
    simp only [mem_filter,mem_product,mem_sigma,mem_range] at *
    omega
  · rintro ⟨k,s⟩ _ ⟨k',s'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ : k = k' ∧ s = s' := by omega
    rfl
  · rintro ⟨i,j⟩ hij
    refine ⟨⟨i-j-1,j⟩,?_,?_⟩
    all_goals simp only [mem_filter,mem_product,mem_sigma,mem_range,Prod.mk.injEq] at * <;> constructor <;> first | trivial | omega
  · rintro ⟨k,s⟩ _
    simp

variable {G : Type} [Fintype G] {D : ℕ}

abbrev Levels (G : Type) (D : ℕ) := Fin (D+1) × G

def upward (p : ℕ) (C : ℕ → G → G → ℝ) (x y : Levels G D) :=
  if y.1.val < x.1.val then C (x.1.val-y.1.val) y.2 x.2 / (p:ℝ)^x.1.val else 0

def across (p : ℕ) (L : G → G → ℝ) (x y : Levels G D) :=
  if x.1 = y.1 then L x.2 y.2 / (p:ℝ)^x.1.val else 0

def bandKernel (p : ℕ) (C : ℕ → G → G → ℝ) (L : G → G → ℝ) (x y : Levels G D) :=
  upward p C x y + upward p C y x + across p L x y

def levels (F : G → ℕ → ℝ) (x : Levels G D) := F x.2 x.1.val

theorem upper_sum (D p : ℕ) (C : ℕ → G → G → ℝ) (F : G → ℕ → ℝ) :
    Scalar.contactForm (upward (D:=D) p C) (levels F) (levels F) =
      ∑ k ∈ range D, ∑ h, ∑ g, C (k+1) g h *
        (∑ s ∈ range (D+1-(k+1)), F h (s+(k+1)) * F g s / (p:ℝ)^(s+(k+1))) := by
  simp only [Scalar.contactForm,Fintype.sum_prod_type,levels,upward,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  refine Eq.trans ?_ (triangle D (fun s k => C k g h * (F h (s+k)*F g s/(p:ℝ)^(s+k))))
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i hj
    rw [Nat.add_sub_of_le hj.le]
    ring
  · ring

theorem same_sum (D p : ℕ) (L : G → G → ℝ) (F : G → ℕ → ℝ) :
    Scalar.contactForm (across (D:=D) p L) (levels F) (levels F) =
      ∑ g, ∑ h, L g h * (∑ s ∈ range (D+1), F g s * F h s / (p:ℝ)^s) := by
  simp only [Scalar.contactForm,Fintype.sum_prod_type,levels,across,mul_sum,ite_mul,
    zero_mul,mul_ite,mul_zero]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by ring

theorem band_contact (D p : ℕ) (C : ℕ → G → G → ℝ) (L : G → G → ℝ) (F : G → ℕ → ℝ) :
    Scalar.contact (bandKernel (D:=D) p C L) (levels F) =
      (∑ k ∈ range D, ∑ h, ∑ g, C (k+1) g h *
        (∑ s ∈ range (D+1-(k+1)), F h (s+(k+1)) * F g s / (p:ℝ)^(s+(k+1)))) +
      (∑ g, ∑ h, L g h * (∑ s ∈ range (D+1), F g s * F h s / (p:ℝ)^s))/2 := by
  rw [← upper_sum,← same_sum]
  let v := levels (D:=D) F
  let a := upward (D:=D) p C
  have he : (∑ i, ∑ j, v i * (a j i * v j)) = ∑ i, ∑ j, v i * (a i j * v j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [Scalar.contact,Scalar.contactForm,bandKernel,add_mul,mul_sum,mul_add,sum_add_distrib]
  rw [he]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.band_contact
