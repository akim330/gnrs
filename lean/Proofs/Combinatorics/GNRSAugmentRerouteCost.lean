import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Disjoint

/-!
# A decreasing cost for rerouting through fixed arms

In the proof of KTW's diverse linkage lemma (`lem:Spaths1`), the
ends of every rerouted path stay in the terminal set. Charge one
unit per step unless both of its vertices lie on one arm. Then a path
starting in an arm and ending outside that arm is charged positively,
because the arms are pairwise disjoint. This works for arbitrary
connected reserves, allowing any number of edges inside an arm.
-/

noncomputable section
open scoped Classical
namespace GNRS.Augment.Reroute

variable {V J : Type*} (A : J → Set V) {x y z : V} {j : J} {P : List V}

/-- Every possible step inside an arm has zero cost. -/
def toll (x y : V) : ℕ := if ∃ j, x ∈ A j ∧ y ∈ A j then 0 else 1

lemma toll_symm (x y : V) : toll A x y = toll A y x := by
  simp only [toll,and_comm]

/-- Read only consecutive pairs, so an unused edge between two
retained vertices cannot affect the cost. -/
def cost : List V → ℕ
  | x :: y :: t => toll A x y + cost (y :: t)
  | _ => 0

lemma split (L : List V) (z : V) (R : List V) :
    cost A (L ++ z :: R) = cost A (L ++ [z]) + cost A (z :: R) := by
  induction L with
  | nil => simp [cost]
  | cons x L ih =>
    cases L with
    | nil => simp [cost]
    | cons y L =>
      simp only [List.cons_append,cost] at ih ⊢
      omega

lemma reverse (P : List V) : cost A P.reverse = cost A P := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    cases P with
    | nil => rfl
    | cons y P =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,split,
        ← List.reverse_cons,ih]
      simp [cost,toll_symm A y x,Nat.add_comm]


variable {A}

/-- Every list contained in one arm has zero cost. -/
lemma free (h : ∀ v ∈ P, v ∈ A j) : cost A P = 0 := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    cases P with
    | nil => rfl
    | cons y P =>
      have e : ∃ k, x ∈ A k ∧ y ∈ A k := ⟨j,h x (by simp),h y (by simp)⟩
      rw [cost,toll,ite_eq_left e,ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-- With disjoint arms, traversing only free edges never changes
which arm the path belongs to. -/
lemma stays (apart : Pairwise fun i j => Disjoint (A i) (A j))
    (start : x ∈ A j) (zero : cost A (x :: P) = 0) (hy : y ∈ x :: P) :
    y ∈ A j := by
  induction P generalizing x with
  | nil =>
    rwa [List.mem_singleton.mp hy]
  | cons z P ih =>
    obtain rfl | h := List.mem_cons.mp hy
    · exact start
    rw [cost,Nat.add_eq_zero_iff] at zero
    have e : ∃ k, x ∈ A k ∧ z ∈ A k := by
      by_contra bad
      have t := zero.1
      rw [toll,ite_eq_right bad] at t
      contradiction
    obtain ⟨k,hx,hz⟩ := e
    have eq : k = j := by_contra fun ne => Set.disjoint_left.mp (apart ne) hx start
    exact ih (eq ▸ hz) zero.2 h

/-- Replace a suffix leaving an arm by one contained in it, at a
strict saving even if all other steps were cost-free. -/
lemma cheaper (apart : Pairwise fun i j => Disjoint (A i) (A j))
    (L R C : List V) (old : y ∈ z :: R) (outside : y ∉ A j)
    (fresh : ∀ v ∈ z :: C, v ∈ A j) :
    cost A (L ++ z :: C) < cost A (L ++ z :: R) := by
  rw [split A L z C,split A L z R,free fresh]
  have h : cost A (z :: R) ≠ 0 := fun e => outside (stays apart (fresh z (by simp)) e old)
  omega


/-- Read the arm from the occupied end toward its start, and cut at
its last occupied vertex. This leaves an entirely fresh suffix. -/
lemma last_contact (U : Set V) (hit : ∃ v ∈ P, v ∈ U) :
    ∃ L z R, P = L ++ z :: R ∧ z ∈ U ∧ ∀ t ∈ R, t ∉ U := by
  induction P with
  | nil => simp at hit
  | cons x P ih =>
    by_cases h : ∃ v ∈ P, v ∈ U
    · obtain ⟨L,z,R,e,hz,away⟩ := ih h
      exact ⟨x :: L,z,R,by rw [e]; rfl,hz,away⟩
    refine ⟨[],x,P,rfl,?_,fun t ht hu => h ⟨t,ht,hu⟩⟩
    obtain ⟨v,hv,hu⟩ := hit
    exact (List.mem_cons.mp hv).elim (fun e => e ▸ hu) (fun he => (h ⟨v,he,hu⟩).elim)

/-- Minimize a natural cost without assuming a finite ambient graph. -/
lemma minimize {T : Type*} (f : T → ℕ) [Nonempty T] : ∃ x, ∀ y, f x ≤ f y := by
  have witness : ∃ n, ∃ t, f t = n := ⟨_,Classical.arbitrary T,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec witness
  exact ⟨x,fun y => hx.trans_le (Nat.find_min' witness ⟨y,rfl⟩)⟩

#print axioms toll_symm
#print axioms split
#print axioms reverse
#print axioms free
#print axioms stays
#print axioms cheaper
#print axioms last_contact
#print axioms minimize

end GNRS.Augment.Reroute
