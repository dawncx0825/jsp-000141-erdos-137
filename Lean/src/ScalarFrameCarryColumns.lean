import ScalarFrameCarryContext
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

namespace Local
open IsLocalRing
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {δ : 𝓞 K} (hd : δ ∈ v.asIdeal) (hn : δ ∉ v.asIdeal^2)
  {n : ℕ} (hp : 0 < n)


theorem cover {k : ℕ} (a : Fin n → ℕ) (hk : ∀ i, k ≤ i.val+n*a i)
    (x : Vec K n) (hx : ∀ i, x i ∈ v.asIdeal^(a i)) : key hd hn hp k x = 0 := by
  let M := model hd hn hp
  change M.s.cut k (Polynomial.evaluate M.r M.s.T n x) = 0
  rw [M.s.vanish]
  change M.s.T^k ∣ ∑ i, M.s.T^i.val*M.r (x i)
  refine Finset.dvd_sum fun i _ => dvd_trans (pow_dvd_pow _ (hk i)) ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (divided hd hn hp (a i) (hx i))

theorem coordinates {k : ℕ} (a : Fin n → ℕ) (hk : ∀ i, k ≤ i.val+n*a i)
    (ha : ∑ i, a i = k) (x y : Vec K n) :
    key hd hn hp k x = key hd hn hp k y ↔ ∀ i, x i - y i ∈ v.asIdeal^(a i) := by
  let D := fun i => 𝓞 K ⧸ v.asIdeal^(a i)
  let f : Vec K n → ∀ i, D i := fun z i => Ideal.Quotient.mk _ (z i)
  have hf : Function.Surjective f := fun z =>
    ⟨fun i => (Ideal.Quotient.mk_surjective (z i)).choose,
      funext fun i => (Ideal.Quotient.mk_surjective (z i)).choose_spec⟩
  have hc : Nat.card (∀ i, D i) = Nat.card (Layers hd hn hp k) := by
    rw [Nat.card_pi,size,← ha,← Finset.prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [← map_pow]
    exact (Ideal.absNorm_apply _).symm
  have hpos : 0 < Nat.card (∀ i, D i) := by
    rw [hc,size,v.absNorm_eq]
    exact pow_pos (pow_pos v.resPrime.property.pos _) _
  let _ := (Nat.card_pos_iff.mp hpos).2
  have hrev (x y : Vec K n) (h : ∀ i, x i - y i ∈ v.asIdeal^(a i)) :
      key hd hn hp k x = key hd hn hp k y := by
    rw [← sub_eq_zero,← map_sub]
    exact cover hd hn hp a hk (x-y) h
  refine ⟨fun h i => ?_,hrev x y⟩
  have he := flip f _ hf (key_surj hd hn hp k) hc
    (fun z w ez => hrev z w (fun j => Ideal.Quotient.eq.mp (congrFun ez j))) x y h
  exact Ideal.Quotient.eq.mp (congrFun he i)

def count (n a d : ℕ) (i : Fin n) : ℕ := a + if i.val < d then 1 else 0

theorem count_cover (a d : ℕ) (hd : d ≤ n) (i : Fin n) :
    n*a+d ≤ i.val+n*count n a d i := by
  unfold count
  split <;> simp only [Nat.mul_add,Nat.mul_zero,Nat.mul_one] <;> omega

theorem count_sum (a d : ℕ) (hd : d ≤ n) :
    ∑ i, count n a d i = n*a+d := by
  simp only [count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.sum_filter]
  have h : (univ.filter (fun i : Fin n => i.val < d)).card = d := by
    rw [← Fintype.card_coe]
    let e : Fin d ≃ ↥(univ.filter (fun i : Fin n => i.val < d)) :=
      ⟨fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt hd⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩,
       fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  simp [h]

end Local

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
