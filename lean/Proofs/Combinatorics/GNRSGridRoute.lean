import Proofs.Combinatorics.GNRSGridRouteAligned
import Proofs.Combinatorics.GNRSGridRouteSelection

/-!
# Routing a square grid through a critical path array

Complete the routing step of Diestel, Gorbunov, Jensen and Thomassen,
*Highly connected sets and the excluded grid theorem*, Theorem 9.
After sorting by first visits and avoiding the small separators,
all visits on any row respect the same column order. Place cuts at
the first visits on each row separately. Every column together with
its reserved row segments now forms a band disjoint from all the
other bands, so the grid routing of Lemma 8 applies.
-/

noncomputable section
open scoped Classical
namespace GNRS.Grid
open SimpleGraph

universe u

namespace Route
variable {V : Type u} {G : SimpleGraph V} {r d : ℕ} {x y : V}

/-- Divide a row at its first visits to the chosen columns. Repeated
visits to a column stay within its own block. -/
private lemma divide (p : G.Walk x y) (Q : Fin d → Set V)
    (hit : ∀ j, ∃ z ∈ p.support, z ∈ Q j)
    (order : ∀ j k : Fin d, j < k →
      ∀ a, a ≤ p.length → p.getVert a ∈ Q j →
      ∀ b, b ≤ p.length → p.getVert b ∈ Q k → a < b) :
    ∃ L : Blocks d (p.length + 1), ∀ (i : Fin (p.length + 1)) j,
      p.getVert i.val ∈ Q j → L.has j i := by
  let times (j : Fin d) := {a : ℕ | p.getVert a ∈ Q j}
  let first (j : Fin d) := sInf (times j)
  have at_first (j : Fin d) : first j ≤ p.length ∧ p.getVert (first j) ∈ Q j := by
    obtain ⟨z,hz,hq⟩ := hit j
    obtain ⟨a,rfl,ha⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨(Nat.sInf_le (s := times j) (m := a) hq).trans ha,
      Nat.sInf_mem (s := times j) ⟨a,hq⟩⟩
  let cut (a : ℕ) := if ha : a < d then first ⟨a,ha⟩ else p.length+1
  have left (j : Fin d) : cut j.val = first j := dite_eq_left j.isLt
  have right (j : Fin d) (a) (ha : a ≤ p.length) (hq : p.getVert a ∈ Q j) :
      a < cut (j.val+1) := by
    unfold cut
    split
    · rename_i h
      exact order j ⟨_,h⟩ (Nat.lt_succ_self _) a ha hq _ (at_first _).1 (at_first _).2
    · exact Nat.lt_succ_of_le ha
  let L : Blocks d (p.length+1) := {
    cut
    inc := fun j hj => (left ⟨j,hj⟩).trans_lt
      (right ⟨j,hj⟩ _ (at_first _).1 (at_first _).2)
    bound := by simp [cut] }
  exact ⟨L,fun i j h => ⟨(left j).trans_le (Nat.sInf_le h),right _ _ (by omega) h⟩⟩

/-- The singleton chain of vertices of a walk. Its blocks are
connected by the chain argument, without erasing any further contacts. -/
private def pointAt (p : G.Walk x y) (i : Fin (p.length+1)) : Set V := {p.getVert i.val}

private lemma point_connected (p : G.Walk x y) (i : Fin (p.length+1)) :
    (G.induce (pointAt p i)).Connected := by
  simp [pointAt]

private lemma point_step (p : G.Walk x y) (i j : Fin (p.length+1))
    (ij : i.val + 1 = j.val) : Touch G (pointAt p i) (pointAt p j) := by
  refine ⟨_,rfl,_,rfl,?_⟩
  rw [← ij]
  exact p.adj_getVert_succ (by omega)

/-- Use an arbitrary participating row to order the columns, keeping
the full linkage until after selection. This also works if only one
row participates. -/
theorem align [Fintype V] (hr : 0 < r) (hd : 0 < d)
    (tight : TightArray G r (d*d+1)) : Nonempty (Aligned G r d) := by
  obtain ⟨S,T,t,h,a,b,p,q,I,J,paths,dis,cols,apart,critical,large,wide,hit⟩ := tight
  let R : Rows G t := ⟨a,b,p,fun i => (paths i).2.2,dis⟩
  have conn (j) : (G.induce (q j)).Connected := by
    obtain ⟨x,y,w,_,e⟩ := cols j
    rw [e]
    exact w.connected_induce_support
  let Q : Columns G h := ⟨q,conn,apart⟩
  obtain ⟨f,mem⟩ := select I large
  let u := f ⟨0,hr⟩
  obtain ⟨c,inj,cJ,order⟩ := Q.ordered R (fun i => (paths i).1)
    (fun i => (paths i).2.1) critical u hd J wide (hit u (mem _))
  let P (i : Fin r) := R.p (f i)
  have meet (i : Fin r) (j : Fin d) : ∃ z ∈ (P i).support, z ∈ q (c j) :=
    hit _ (mem i) _ (cJ j)
  choose L loc using fun i => divide (P i) (fun j => q (c j)) (meet i) (order (f i))
  let row (j : Fin d) (i : Fin r) := (L i).part (pointAt (P i)) j
  have row_dis {j k : Fin d} {i l : Fin r} {v : V}
      (hi : v ∈ row j i) (hl : v ∈ row k l) : i = l ∧ j = k := by
    obtain ⟨a,ha,ea⟩ := hi
    obtain ⟨b,hb,eb⟩ := hl
    change v = (P i).getVert a.val at ea
    change v = (P l).getVert b.val at eb
    have eq := R.identify (i := f i) (j := f l) (k := a.val) (l := b.val)
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) (ea.symm.trans eb)
    have il := f.injective eq.1
    subst l
    have ab : a = b := Fin.ext eq.2
    subst b
    exact ⟨rfl,(L i).unique ha hb⟩
  have own {i : Fin r} {j k : Fin d} {v : V}
      (a : v ∈ row j i) (b : v ∈ q (c k)) : j = k := by
    obtain ⟨z,hz,e⟩ := a
    change v = (P i).getVert z.val at e
    exact (L i).unique hz (loc i z k (e ▸ b))
  have meets (j : Fin d) (i : Fin r) : (row j i ∩ q (c j)).Nonempty := by
    obtain ⟨v,hv,hq⟩ := meet i j
    obtain ⟨z,rfl,hz⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    let a : Fin ((P i).length+1) := ⟨z,Nat.lt_succ_of_le hz⟩
    exact ⟨_,⟨a,loc i a j hq,rfl⟩,hq⟩
  let B (j : Fin d) : Band G r := {
    row := row j
    col := q (c j)
    conn := fun i => (L i).connected _ (point_connected (P i)) (point_step (P i)) j
    apart := fun i l ne => Set.disjoint_left.mpr fun _ hi hl => ne (row_dis hi hl).1
    cross := conn _
    meets := meets j }
  refine ⟨⟨B,?_,fun i => (L i).touch _ (point_step (P i))⟩⟩
  intro j k ne
  apply Set.disjoint_left.mpr
  rintro v (a | ⟨i,a⟩) (b | ⟨l,b⟩)
  · exact Set.disjoint_left.mp (apart _ _ (inj.ne ne)) a b
  · exact ne (own b a).symm
  · exact ne (own a b)
  · exact ne (row_dis a b).2

#print axioms divide
#print axioms pointAt
#print axioms point_connected
#print axioms point_step
#print axioms align

end Route

/-- Qualitative routing bound for a critical array. All choices of
sizes precede the host graph, even the order of its linkage. -/
theorem routing : TightRouting.{u} := by
  intro n hn
  let r := n*n
  let d := r^n * (n*n)
  have hr : 0 < r := Nat.mul_pos hn hn
  have hd : 0 < d := Nat.mul_pos (pow_pos hr _) hr
  refine ⟨r,d*d+1,hr,Nat.succ_pos _,?_⟩
  intro V _ G tight
  obtain ⟨A⟩ := Route.align hr hd tight
  exact A.model hn le_rfl le_rfl

#print axioms routing
end GNRS.Grid
