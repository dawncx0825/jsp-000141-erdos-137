import JSP300.CoverFieldFit

/- Adaptation of the local calculation of Erdos364.CoverField to a single
active place. The hypothesis on the two neighbours is entirely removed. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.Directions Erdos364.Quadratic Erdos364.CoverField
open IsUltrametricDist Polynomial

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [NormedField L] [IsUltrametricDist L]
  {r ζ I z : K} {n p : ℕ}

theorem good_scalar (J : Jet K L) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hsq : p^2 ∣ n) : J.Good ((n:K)/36) := by
  have use (a b : ℕ) (hu : b.Coprime p) (h : (n:K)/36 = (a:K)/b) :
      J.Good ((n:K)/36) := by
    rw [h]
    exact Jet.good_div_unit (natCast_mem J.integral a) (natCast_mem J.integral b)
      (coprime_unit hu hsmall)
  by_cases h2 : p=2
  · subst p
    obtain ⟨a,ha⟩ := hsq
    exact use a 9 (by decide) (by rw [ha]; push_cast; ring)
  by_cases h3 : p=3
  · subst p
    obtain ⟨a,ha⟩ := hsq
    exact use a 4 (by decide) (by rw [ha]; push_cast; ring)
  have hu : (36:ℕ).Coprime p := by
    rw [show 36 = 2^2*3^2 by decide]
    exact (((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)).pow_left 2).mul_left
      (((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm h3)).pow_left 2)
  exact use n 36 hu (by norm_num)

theorem active_lt (hn0 : n ≠ 0) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hsq : p^2 ∣ n) (hn : ‖(n:K)‖ < 1) : ‖(n:K)‖ < ‖(6:K)‖ := by
  let J : Jet K K := ⟨RingHom.id K, fun _ => rfl, fun _ => 0,
    by intros; simp, by intros; simp; positivity⟩
  have hh := (good_scalar J hp hsmall hsq).1
  rw [norm_div,div_le_one (norm_pos_iff.mpr (by norm_num : (36:K) ≠ 0)),
    show (36:K)=6^2 by norm_num,norm_pow] at hh
  have hpos := norm_pos_iff.mpr (show (n:K) ≠ 0 by exact_mod_cast hn0)
  nlinarith [norm_nonneg (6:K)]

/-- At a prescribed nearby target the same scaled polynomial is étale.
This also covers the case of a tie between nearby targets above 2. -/
lemma goodDisplacement (hnat : n ≠ 0) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1) (hsq : p^2 ∣ n) (hn : ‖(n:K)‖ < 1) (hr : r^2 = 3)
    (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    {t : K} (ht : t^12 = 1) (hd : ‖z-t‖*‖(6:K)‖ ≤ ‖(n:K)‖)
    (J : Jet K L) (hg : J.Good r) : J.Good ((z-t)/((n:K)/6)) ∧ J.Good z := by
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  have hgt := Jet.good_target (Jet.good_zeta hr hg hz) hζ ht
  have hgi : J.Good I := Jet.good_target (Jet.good_zeta hr hg hz) hζ
    (by rw [show 12=2*6 by rfl,pow_mul,hi]; norm_num)
  have hh := good_scalar J hp hsmall hsq
  have hn0 : (n:K) ≠ 0 := by exact_mod_cast hnat
  have hn36 : (n:K)/36 ≠ 0 := div_ne_zero hn0 (by norm_num)
  let w := (z-t)/((n:K)/6)
  have hw : t+6*((n:K)/36)*w = z := by
    unfold w
    rw [show 6*((n:K)/36) = n/6 by ring,mul_div_cancel₀ _ (div_ne_zero hn0 (by norm_num))]
    ring
  have hw' : ‖w‖ ≤ 1 := by
    unfold w
    rw [norm_div,div_le_one (norm_pos_iff.mpr (div_ne_zero hn0 (by norm_num))),
      norm_div,le_div_iff₀ (norm_pos_iff.mpr (by norm_num))]
    exact hd
  have hnorm : ‖I‖ = 1 := unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hi]; norm_num)
  have hu : ‖2*I*(n:K)‖ ≤ 1 := by
    rw [norm_mul,norm_mul,hnorm,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hn.le).trans
      (by simpa using norm_natCast_le_one K 2)
  have hz' := cover_unit hu he
  have hder : ‖eval w (derivative (scaled t ((n:K)/36) I))‖ = 1 := by
    rw [scaled_derivative hn36 hw,norm_mul,norm_pow,hz',one_pow,one_mul,
      show 36*((n:K)/36) = n by ring,sub_eq_add_neg]
    have hlt : ‖-(I*(n:K))‖ < ‖z^6‖ := by
      rw [norm_neg,norm_mul,hnorm,one_mul,norm_pow,hz',one_pow]
      exact hn
    rw [norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le,norm_pow,hz',one_pow]
  have hgw := Jet.good_scaled hgt hh hgi hw' (scaled_root ht hn36 (by rw [he]; ring) hw) hder
  have hg6 : J.Good 6 := by simpa using (show J.Good (↑(6:ℕ)) from natCast_mem J.integral 6)
  exact ⟨hgw,hw ▸ hgt.add ((hg6.mul hh).mul hgw)⟩

/-- A prescribed fitted label works for every jet. -/
theorem fitNear (L : Type*) [NormedField L] [IsUltrametricDist L]
    (hr : r^2 = 3) (hz : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1)
    (hnat : n ≠ 0) (hp : p.Prime) (hsmall : ‖(p:K)‖ < 1)
    (hsq : p^2 ∣ n) (he : z^12-1=2*I*n*z^6)
    (i : Fin 12) (hd : ‖z-ζ^i.val‖*‖(6:K)‖ ≤ ‖(n:K)‖) : Fit L hr z ζ n p i := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hn : ‖(n:K)‖ < 1 := by
    obtain ⟨k,hk⟩ := hpn
    rw [hk,Nat.cast_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K k)).trans_lt hsmall
  let f := embed hr
  have hz' : ζ^2-f root*ζ+1 = 0 := by rw [embed_root]; exact hz
  have hζ := primitive (by norm_num) (by norm_num) hr hz
  have ht : (ζ^i.val)^12 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  obtain ⟨j,hj,hfit,a,b,hx,hy,ha,hb⟩ :=
    local_flag_at f (small hr) sq_root hz' hi n (active_lt hnat hp hsmall hsq hn) he ht hd
  have hji : j = i.val := by
    have htest := difference f root ζ (ζ^j) (ζ^i.val) _ (fits f sq_root hz' j)
    rw [hfit] at htest
    have hne := Directions.slope f sq_root hz' _ hfit
    have hneq := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne))
    exact (hζ.pow_inj i.isLt hj (sub_eq_zero.mp ((mul_eq_zero.mp htest.symm).resolve_right hneq))).symm
  subst j
  refine ⟨a,b,hx,?_,ha,?_,?_⟩
  · rw [embed_root] at hy; exact hy
  · rwa [norm_div (n:K),le_div_iff₀ (norm_pos_iff.mpr (by norm_num))]
  intro J hg
  let F := basis i
  let X := z+1
  let Y := ζ*z+(f root-ζ)
  have det : f F.x*f F.v-f F.y*f F.u = 1 := by
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  have h1 : X = a*f F.x+b*f F.u := hx
  have h2 : Y = a*f F.y+b*f F.v := hy
  have ha' : a = X*f F.v - Y*f F.u := by rw [h1,h2]; linear_combination -a*det
  have hb' : b = -wedge f root ζ z F := by
    change b = -(X*f F.y-Y*f F.x)
    rw [h1,h2]
    linear_combination -b*det
  obtain ⟨hw,hz''⟩ := goodDisplacement hnat hp hsmall hsq hn hr hz hi he ht hd J hg
  have hgζ := Jet.good_zeta hr hg hz
  have sub (x y : K) (h1 : J.Good x) (h2 : J.Good y) : J.Good (x-y) := by
    rw [sub_eq_add_neg]; exact h1.add h2.neg
  have haa : J.Good a := by
    have hX : J.Good X := hz''.add J.good_one
    have hY : J.Good Y := (hgζ.mul hz'').add (sub _ _ (integral hr hg _) hgζ)
    rw [ha']
    exact sub _ _ (hX.mul (integral hr hg _)) (hY.mul (integral hr hg _))
  have hn0 : (n:K) ≠ 0 := by exact_mod_cast hnat
  have heq : b/a = ((n:K)/6)*(((z-ζ^i.val)/((n:K)/6))*(ζ*f F.x-f F.y)/a) := by
    rw [hb',difference f root ζ (ζ^i.val) z F hfit]
    rw [← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ (div_ne_zero hn0 (by norm_num))]
    ring
  rw [heq]
  apply Jet.scalar_mul _ _ (Jet.loss_scalar hr hg hp hsmall n)
    (Jet.good_div_unit (hw.mul (sub _ _ (hgζ.mul (integral hr hg _)) (integral hr hg _))) haa ha)
  · unfold Jet.loss; split_ifs <;> positivity
  · unfold Jet.loss; split_ifs
    · exact le_rfl
    · rw [← embed_root hr]; exact small hr _
    · exact hsmall.le

end Erdos137.Relative
#print axioms Erdos137.Relative.fitNear
