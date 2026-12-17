import UpPolarTested
import ScalarFramePriorOrbit
import OAI.NumberTheory.Beal.Residue.Norm
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Function
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {n M : ℕ}
  (J : I → Ideal (𝓞 K))

theorem isolate (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (hm : ∀ i, (M:𝓞 K) ∈ J i) (hp : n.Coprime M)
    (x : ModO K n) (y : ∀ i, 𝓞 K ⧸ J i) :
    ∃ z : 𝓞 K, modO n z = x ∧ ∀ i, Ideal.Quotient.mk (J i) z = y i := by
  obtain ⟨u,hu⟩ := modO_surjective x
  obtain ⟨v,hv⟩ := Ideal.quotientInfToPiQuotient_surj (I:=J) hJ y
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [Ideal.quotientInfToPiQuotient_mk] at hv
  have hc : IsCoprime (n:𝓞 K) (M:𝓞 K) := by
    simpa only [map_natCast] using hp.isCoprime.map (Int.castRingHom (𝓞 K))
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨a*n*w+b*M*u,?_,?_⟩
  · have ht := congrArg (modO (K:=K) n) hab
    simp only [map_add,map_mul,map_natCast,ModO.cast_self,mul_zero,zero_add,map_one] at ht
    simp only [map_add,map_mul,map_natCast,ModO.cast_self,mul_zero,zero_mul,zero_add,ht,one_mul,hu]
  intro i
  let π := Ideal.Quotient.mk (J i)
  have ht := congrArg π hab
  have hz : π (M:𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hm i)
  simp only [map_add,map_mul,hz,mul_zero,add_zero,map_one] at ht
  change π _ = _
  simp only [map_add,map_mul,hz,mul_zero,zero_mul,add_zero,ht,one_mul]
  exact congrFun hv i

theorem bounded_lift (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (hm : ∀ i, (M:𝓞 K) ∈ J i) (hp : n.Coprime M) (hn : 0 < n*M) :
    ∃ y : (ModO K n × (∀ i, 𝓞 K ⧸ J i)) → 𝓞 K,
      (∀ x, modO n (y x) = x.1) ∧
      (∀ x i, Ideal.Quotient.mk (J i) (y x) = x.2 i) ∧
      ∀ (σ : K →+* ℂ) x, ‖σ (y x:K)‖ ≤
        ModO.repConstant (RingOfIntegers.basis K) * (n*M:ℕ) := by
  letI : NeZero (n*M) := ⟨hn.ne'⟩
  let B := RingOfIntegers.basis K
  choose z hz hw using fun x : ModO K n × (∀ i, 𝓞 K ⧸ J i) => isolate J hJ hm hp x.1 x.2
  let y := fun x => ModO.rep B (modO (n*M) (z x))
  have hd (x) : ((n*M:ℕ):𝓞 K) ∣ y x - z x := by
    apply modO_eq_zero.mp
    rw [map_sub,show modO (n*M) (y x) = _ from ModO.modO_rep B _,sub_self]
  refine ⟨y,fun x => ?_,fun x i => ?_,fun σ x => ModO.norm_rep_le B _ σ⟩
  · rw [← hz x,← sub_eq_zero,← map_sub,modO_eq_zero]
    exact dvd_trans (by rw [Nat.cast_mul];exact dvd_mul_right _ _) (hd x)
  rw [← hw x i,Ideal.Quotient.eq]
  obtain ⟨t,ht⟩ := hd x
  rw [ht,Nat.cast_mul]
  exact (J i).mul_mem_right _ ((J i).mul_mem_left _ (hm i))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.bounded_lift
