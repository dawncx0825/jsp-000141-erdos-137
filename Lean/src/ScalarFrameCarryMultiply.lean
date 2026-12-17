import ScalarFrameCarryFlow
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


variable {K : Type} [Field K] {n : ℕ}
namespace Polynomial
variable (r : 𝓞 K →+* R) (T : R)

def evaluate (n : ℕ) : Vec K n →+ R where
  toFun := fun x => ∑ i, T^i.val * r (x i)
  map_zero' := by simp
  map_add' := by simp [mul_add,Finset.sum_add_distrib]

def pick (i : Fin n) (c : 𝓞 K) : Vec K n := Pi.single i c

theorem lin_pick (i : Fin n) (c : 𝓞 K) (x : Vec K n) :
    lin (pick i c) x = c * x i := by
  unfold lin pick
  rw [Fintype.sum_eq_single i]
  · simp
  intro j hj
  simp [hj]

def atIndex (n : ℕ) [NeZero n] (i j : Fin n) :=
  (⟨(i.val+j.val)%n,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin n)

def spread (n : ℕ) : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm

def residue (n : ℕ) [NeZero n] (δ : 𝓞 K) : Bil K n where
  m := n*n
  fst := fun i u =>
    let z := spread n u
    pick z.1 (if atIndex n z.1 z.2 = i then δ ^ ((z.1.val+z.2.val)/n) else 0)
  snd := fun _ u => pick (spread n u).2 1

variable [NeZero n] (δ : 𝓞 K)

theorem residue_apply (x y : Vec K n) (i : Fin n) :
    (residue n δ).prod x y i =
      ∑ z : Fin n × Fin n, if atIndex n z.1 z.2 = i then
        δ^((z.1.val+z.2.val)/n)*x z.1*y z.2 else 0 := by
  unfold Bil.prod
  refine Fintype.sum_equiv (spread n) _ _ fun u => ?_
  simp only [residue,lin_pick,one_mul]
  split <;> simp

theorem residue_term (ht : T^n = r δ) (i j : Fin n) (x y : 𝓞 K) :
    T^(atIndex n i j).val * r (δ^((i.val+j.val)/n)*x*y) =
      (T^i.val*r x) * (T^j.val*r y) := by
  rw [map_mul,map_mul,map_pow,← ht,← pow_mul]
  calc _ = T^((i.val+j.val)%n + n*((i.val+j.val)/n)) * r x * r y := by
          rw [pow_add]
          dsimp [atIndex]
          ring
       _ = _ := by rw [Nat.mod_add_div,pow_add]; ring

theorem multiply (ht : T^n = r δ) (x y : Vec K n) :
    evaluate r T n ((residue n δ).prod x y) =
      evaluate r T n x * evaluate r T n y := by
  change (∑ i : Fin n, T^i.val * r ((residue n δ).prod x y i)) =
    (∑ i : Fin n, T^i.val*r (x i))*(∑ i : Fin n, T^i.val*r (y i))
  simp only [residue_apply,map_sum,Finset.mul_sum]
  rw [sum_comm]
  calc _ = ∑ z : Fin n × Fin n, (T^z.1.val*r (x z.1))*(T^z.2.val*r (y z.2)) := by
          refine sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_eq_single (atIndex n z.1 z.2)]
          · simp only [ite_true]
            exact residue_term r T δ ht _ _ _ _
          intro i hi
          simp [hi.symm]
       _ = _ := by rw [Fintype.sum_prod_type,sum_comm]; simp [Finset.sum_mul]

end Polynomial

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
