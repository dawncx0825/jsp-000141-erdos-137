import ScalarFrameCarryIdeal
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


include hd hn in
theorem mapped (a : ℕ) (x : 𝓞 K) :
    x ∈ v.asIdeal^a ↔ (Local.map v δ)^a ∣ Local.map v x := by
  let _ := dvr v
  rw [← image_pow,(irreducible hd hn).maximalIdeal_eq,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem divided (a : ℕ) {x : 𝓞 K} (h : x ∈ v.asIdeal^a) :
    (model hd hn hp).s.T^(n*a) ∣ (model hd hn hp).r x := by
  rw [pow_mul,(model hd hn hp).pow]
  change (Root.embed (uniform hd hn) n (Local.map v δ))^a ∣
    Root.embed (uniform hd hn) n (Local.map v x)
  rw [← map_pow]
  exact map_dvd _ ((mapped hd hn a x).mp h)

abbrev Layers (k : ℕ) := (model hd hn hp).s.Trunc k

def key (k : ℕ) : Vec K n →+ Layers hd hn hp k := (model hd hn hp).extraction k

theorem key_surj (k : ℕ) : Function.Surjective (key hd hn hp k) := by
  let _ : NeZero n := ⟨hp.ne'⟩
  exact (model hd hn hp).onto_extract k

theorem size (k : ℕ) : Nat.card (Layers hd hn hp k) = Ideal.absNorm v.asIdeal ^ k := by
  let _ := domain hd hn hp
  let _ := finite v
  rw [Layers,Uniform.card,card,v.absNorm_eq]

theorem vanishing {a k : ℕ} (hk : k ≤ n*a) (x : Vec K n)
    (hx : ∀ i, x i ∈ v.asIdeal^a) : key hd hn hp k x = 0 := by
  let M := model hd hn hp
  change M.s.cut k (Polynomial.evaluate M.r M.s.T n x) = 0
  rw [M.s.vanish]
  change M.s.T^k ∣ ∑ i, M.s.T^i.val*M.r (x i)
  exact Finset.dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hk) (divided hd hn hp a (hx i))) _

theorem equal {a k : ℕ} (hk : k ≤ n*a) (x y : Vec K n)
    (hxy : ∀ i, x i - y i ∈ v.asIdeal^a) : key hd hn hp k x = key hd hn hp k y := by
  rw [← sub_eq_zero,← map_sub]
  exact vanishing hd hn hp hk (x-y) hxy

end Local

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
