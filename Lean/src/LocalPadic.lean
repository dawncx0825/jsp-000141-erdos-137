import CoverScale
import LocalActive
import Erdos137.MixedRestricted

/- Local active branch adapted from Erdos364.CoverField.CoverPadic,
for a single squared prime dividing n. -/

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField
open NumberField OAI.NumberTheory.Beal.Jets Stability Real
noncomputable section

variable {p : Nat.Primes} {n : ℕ} {E K : Type} [Field E] [NumberField E] [Field K]
  [NumberField K] [Algebra E K] {u q : E} {r ζ I z : K} {i : Fin 12}

lemma local_padic_row (σ : E →+* ℂ_[p]) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z) :
    ∃ b j w : ℂ_[p], b^2-σ u*b+1 = 0 ∧ j^2 = -1 ∧ w^12-1=2*j*n*w^6 ∧
      σ q = Orbit.coord (σ u) b w := by
  obtain ⟨τ,hτ⟩ := extend_padic (K:=K) σ
  refine ⟨τ ζ,τ I,τ z,?_⟩
  rw [← hτ u,← hτ q,hur,hq]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [map_pow,map_mul,map_sub,map_add,map_zero,map_one] using congrArg τ hz
  · rw [← map_pow,hi,map_neg,map_one]
  · simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,map_natCast] using congrArg τ he
  · simp only [Orbit.coord,map_div₀,map_mul,map_add,map_sub,map_one]

lemma local_padic_unit {j w : ℂ_[p]} (hi : j^2 = -1) (he : w^12-1=2*j*n*w^6) :
    ‖w‖ = 1 := by
  have hj : ‖j‖ = 1 := Directions.unit_norm (n:=4) (by decide)
    (by rw [show 4=2*2 by rfl,pow_mul,hi]; norm_num)
  exact Directions.cover_unit (Jet.mul_bound
    (Jet.mul_bound (by simpa using IsUltrametricDist.norm_natCast_le_one ℂ_[p] 2) hj.le)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[p] n)) he

def scaleC (n : ℕ) (p : Nat.Primes) :=
  Mixed.proximity p.val (n.factorization p.val) * log p.val

def scaleD (n : ℕ) (p : Nat.Primes) :=
  Mixed.weakJet p.val (n.factorization p.val) * log p.val

theorem padicActive (σ : E →+* ℂ_[p]) (hn : 0 < n) (hs : p.val^2 ∣ n)
    (hu : u^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    (hf : projected hu q n (atPlace σ) i) :
    ‖σ (flagRatio hu q i)‖ ≤ exp (-scaleC n p) ∧
    ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ u) →
      ‖J.D (σ (flagRatio hu q i))‖ ≤ exp (-scaleD n p) := by
  let : Algebra E ℂ_[p] := σ.toAlgebra
  have hu' : (σ u)^2 = 3 := by rw [← map_pow,hu,map_ofNat]
  have hd : p.val ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs
  have hm := (p.prop.pow_dvd_iff_le_factorization hn.ne').mp hs
  have hc : scaleC n p = localC n p := by
    rw [scaleC,Mixed.proximity,ite_eq_left hm,localC,ite_eq_left hd]
    rfl
  have hD : scaleD n p = localD n p := by
    rw [scaleD,Mixed.weakJet,Mixed.jet,ite_eq_left hm,localD,ite_eq_left hd]
    rfl
  rw [hc,hD]
  obtain ⟨b,j,w,hb,hj,hw,hcoord⟩ := local_padic_row σ hz hi he hur hq
  have hw0 := Orbit.denom (Orbit.off_target hj hn hw)
  have hmap : σ (flagError hu q i) = flagError hu' (σ q) i :=
    flagError_map hu hu' rfl q i
  have hnear : ‖w-b^i.val‖*‖(6:ℂ_[p])‖ ≤ ‖(n:ℂ_[p])‖ := by
    unfold projected at hf
    rw [le_max_iff,atPlace_order,atPlace_order,← le_max_iff] at hf
    simp only [map_mul,map_ofNat,map_natCast,hmap,hcoord] at hf
    exact (near_iff hu' hb (local_padic_unit hj hw) hw0 i).mpr hf
  obtain ⟨a,c,hx,hy,_,hc,hjet⟩ :=
    fitNear ℂ_[p] hu' hb hj hn.ne' p.prop (norm_prime_lt p) hs hw i hnear
  have hQ : (w+1)*σ q = b*w+(σ u-b) := by
    rw [hcoord,Orbit.coord,mul_div_cancel₀ _ hw0]; ring
  obtain ⟨ha',hc'⟩ := flag_coefficients hu' i hQ hx hy
  have hrat : σ (flagRatio hu q i) = c/a := by
    have hmap' : σ (flagRatio hu q i) = flagRatio hu' (σ q) i :=
      flagRatio_map hu hu' rfl q i
    rw [hmap',← ha',← hc',mul_div_mul_left _ _ hw0]
    rfl
  rw [hrat,← c_scale hn.ne' hd σ]
  refine ⟨hc,?_⟩
  intro J hg
  have hr0 : σ u ≠ 0 := by intro e; rw [e] at hu'; norm_num at hu'
  have hp0 : (p.val:ℂ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hl : 0 < Jet.loss (σ u) p.val := by unfold Jet.loss; split_ifs <;> positivity
  apply (mul_le_mul_iff_left₀ hl).mp
  rw [d_scale hu' hd,← c_scale hn.ne' hd σ]
  exact hjet J hg

end
end Erdos137.Relative
#print axioms Erdos137.Relative.padicActive
