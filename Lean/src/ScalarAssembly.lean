import ScalarPacket
import ScalarLift
import ScalarContact

/- Passing from finitely many constant pieces and discounted local
kernel computations to the mass, leading-row and volume terms in frame_step. -/
namespace Erdos137.Scalar
open Finset
noncomputable section

variable {I H S : Type*} [Fintype I] [Fintype H] [Fintype S]

theorem moments_of_orders (p : I → ℝ) (q : H → ℝ) (r : S → ℝ)
    (h : univ.val.map p = univ.val.map q + univ.val.map r)
    (f : ℝ → ℝ) :
    (∑ i, f (p i)) = (∑ j, f (q j)) + ∑ k, f (r k) := by
  have he := congrArg (fun x : Multiset ℝ => (x.map f).sum) h
  simpa only [Multiset.map_add,Multiset.sum_add,Multiset.map_map,Finset.sum_map_val,
    Function.comp_def] using he

theorem packet_square (n : ℕ) (d R₂ : ℝ) (T : Profile)
    (p : I → Profile) (f : H → Profile) (μ t a : S → ℝ)
    (q : S → I → ℝ) (r : S → H → ℝ)
    (hp : ∀ i, (p i).Q = ∑ s, μ s*(q s i)^2)
    (hf : ∀ i, (f i).Q = ∑ s, μ s*(r s i)^2)
    (ht : ∑ s, μ s*(t s)^2 = 2*d*T.Q)
    (ha : ∑ s, μ s*(a s)^2 = d*R₂)
    (hm : ∀ s, univ.val.map (q s) =
      univ.val.map (fun i : Fin (n+1) => order n (t s) (a s) i.val) + univ.val.map (r s)) :
    (∑ i, (p i).Q) =
      (2*d*(n+1)*n^2*T.Q+d*index n*R₂/2) + ∑ j, (f j).Q := by
  have he (s : S) : (∑ i, μ s*(q s i)^2) =
      ((n:ℝ)+1)*n^2*(μ s*(t s)^2) + index n/2*(μ s*(a s)^2) +
        ∑ j, μ s*(r s j)^2 := by
    have h := moments_of_orders _ _ _ (hm s) (fun x => x^2)
    rw [Fin.sum_univ_eq_sum_range (fun i => (order n (t s) (a s) i)^2),order_sq] at h
    rw [← mul_sum,← mul_sum,h]
    ring
  simp_rw [hp,hf]
  rw [sum_comm,sum_comm (f:=fun j s => μ s*(r s j)^2)]
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,ht,ha]
  ring

def gram (n : ℕ) := ∑ i ∈ range (n+1), logBinom n i

theorem packet_leading (n : ℕ) (d P U : ℝ) (T : Profile)
    (μ t a L : S → ℝ)
    (ht : ∑ s, μ s*t s = 2*d*T.R)
    (hp : ∑ s, μ s*(a s*L s) = U+P) :
    (∑ s, μ s*(∑ i ∈ range (n+1), order n (t s) (a s) i*gs n (L s) i)) -
      2*d*(n*T.R)*gram n = index n*(U + P) := by
  have he (s : S) :
      μ s*(∑ i ∈ range (n+1), order n (t s) (a s) i*gs n (L s) i) =
        index n*(μ s*(a s*L s)) + n*gram n*(μ s*t s) := by
    rw [gs_weighted,gram]
    ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hp,ht]
  ring

theorem packet_flags (n : ℕ) (μ w L : S → ℝ) :
    (∑ s, μ s*(∑ i ∈ range (n+1), w s*centered n i*gs n (L s) i)) =
      index n*(∑ s, μ s*(w s*L s)) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [flag_weighted]
  ring

/-- Local computations before summing over finite places. The inequalities
on V and C allow lower estimates for the pivot and upper estimates for
the contact. The base different can likewise be overestimated. -/
theorem packet_volume (n : ℕ) (d E D V C U R₂ : ℝ) (T : Profile)
    (μ vol pivot cut mean : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s)
    (hv : ∀ s, index n*(pivot s-cut s/2)+(n+1)*mean s ≤ vol s)
    (hp : d*(V+(E-D)/2*R₂)+U ≤ ∑ s, μ s*pivot s)
    (hc : (∑ s, μ s*cut s) ≤ d*(C+(E-D)/2*R₂))
    (hm : 2*d*(n^2*T.C+E/2*(n^2*T.Q)) ≤ ∑ s, μ s*mean s) :
    (let δ := (E-D)/2*R₂
     index n*(d*(V+δ)+U-d*(C+δ)/2)+(n+1)*(2*d*(n^2*T.C+E/2*(n^2*T.Q)))) ≤
      ∑ s, μ s*vol s := by
  have hj : 0 ≤ index n := by unfold index; positivity
  dsimp only
  calc
    _ ≤ index n*((∑ s, μ s*pivot s)-(∑ s, μ s*cut s)/2) +
        (n+1)*(∑ s, μ s*mean s) := by
      gcongr
    _ = ∑ s, μ s*(index n*(pivot s-cut s/2)+(n+1)*mean s) := by
      rw [div_eq_mul_inv,sum_mul,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      ring
    _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hv s) (hμ s)

end
end Erdos137.Scalar
