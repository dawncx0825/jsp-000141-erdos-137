import JSP300.JetFlag
import JSP300.JetScalar

namespace Erdos364.Jet
open Erdos364.Directions
variable {K L R : Type*} [NormedField K] [NormedField L] [CommRing R]
  [IsUltrametricDist K] [IsUltrametricDist L] [CharZero K]
  {ζ z I : K} {n p : ℕ} {r : R}

noncomputable def loss (r : K) (p : ℕ) : ℝ :=
  if p = 2 then 1 else if p = 3 then ‖r‖ else ‖(p:K)‖

omit [CharZero K] in
theorem loss_scalar {J : Jet K L} {u : K} (hr : u^2 = 3) (hg : J.Good u)
    (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1) (n : ℕ) :
    ‖J.D ((n:K)/6)‖*loss u p ≤ ‖(n:K)/6‖ := by
  unfold loss
  split
  · rename_i he; subst p
    rw [mul_one]
    exact scalar_two hr hg (by simpa using hsmall) n
  split
  · rename_i he; subst p
    exact scalar_three hr hg (by simpa using hsmall) n
  exact scalar_large J hp hsmall n

/-- The three active rows of the local table in multiplicative form.
The loss factor is 1 at 2, the norm of √3 at 3 and the norm of p otherwise. -/
theorem active_estimate (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (hr : r^2 = 3)
    (hz : ζ^2-f r*ζ+1 = 0) (hI : I^2 = -1)
    (h : Triple n) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1) (hpn : p ∣ n)
    (he : z^12-1 = 2*I*n*z^6) :
    ∃ i < 12, ‖z-ζ^i‖*‖(6:K)‖ ≤ ‖(n:K)‖ ∧ ∃ a b : K,
      z+1 = a*f (flag hr i).x + b*f (flag hr i).u ∧
      ζ*z+(f r-ζ) = a*f (flag hr i).y + b*f (flag hr i).v ∧
      ‖a‖ = 1 ∧ ‖b/a‖ ≤ ‖(n:K)/6‖ ∧
      ∀ J : Jet K L, (∀ x, J.Good (f x)) →
        ‖J.D (b/a)‖*loss (f r) p ≤ ‖(n:K)/6‖ := by
  have hn : ‖(n:K)‖ < 1 := by
    obtain ⟨k,hk⟩ := hpn
    rw [hk,Nat.cast_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K k)).trans_lt hsmall
  obtain ⟨i,hi,hnear,a,b,q,hx,hy,ha,hb,heq,hjet⟩ :=
    active_ratio (L:=L) f hf hr hz hI h hn he
  refine ⟨i,hi,hnear,a,b,hx,hy,ha,?_,?_⟩
  · rwa [norm_div (n:K),le_div_iff₀ (norm_pos_iff.mpr (by norm_num))]
  intro J hg
  rw [heq]
  have h3 : (f r)^2 = 3 := by
    rw [← map_pow,hr,show (3:R) = 1+1+1 by ring,map_add,map_add,map_one]; ring
  apply scalar_mul _ _ (loss_scalar h3 (hg r) hp hsmall n) (hjet J hg)
  · unfold loss; split_ifs <;> positivity
  · unfold loss; split_ifs
    · exact le_rfl
    · exact hf r
    · exact hsmall.le

end Erdos364.Jet
