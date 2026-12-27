import Proofs.Combinatorics.GNRSStripDouble

/-!
# Selecting a strip of any prescribed width

Reserve t+15 columns per window, of which exactly t lie strictly
between the two cut columns. An extra initial column ensures the
complementary arc has a route back to the perimeter. The strip
retains all t interior bars in the compressed graph.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R J Z : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}


/-- Sufficient number of bars in the monotone subtransaction. -/
def width (p t : ℕ) := cost p * (t+15)

/-- Consecutive full windows with an unused initial column. -/
def layout (t : ℕ) (wide : width p t ≤ w) : Blocks w (cost p) where
  left i := i.val*(t+15)+3
  right i := i.val*(t+15)+t+12
  start _ := by omega
  ordered _ := by omega
  stop i := by
    have bound := (Nat.mul_le_mul_right (t+15) i.isLt).trans wide
    rw [Nat.succ_mul] at bound
    omega
  gap i j lt := by
    have bound := Nat.mul_le_mul_right (t+15) (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at bound
    omega

/-- All labels used by the surgery, including the retained traces.
The left and right gaps support nontrivial new perimeters. -/
structure Chosen (m : Marks M R) (t l x r : ℕ) (Z : Finset V)
    (d : Corners V) (A T : Set V) (X Y : List V) (F : Set (List V)) : Prop where
  small : Z.card ≤ 2*Mesh.jumpCost p
  initial : 0 < l
  final : r+1 < w
  label : Label m l x (x+t+1) r d
  insert : Insert G S R Z d A T X Y F
  intact : m.Intact x (x+t+1) d Z A T X Y

theorem Joined.choose [Finite V] (j : Joined s z m o b f g rev)
    (t : ℕ) (wide : width p t ≤ w) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ l x r Z d A T X Y F, Chosen m t l x r Z d A T X Y F := by
  let W := layout t wide
  let left (i : Fin (cost p)) := W.left i+4
  let right (i : Fin (cost p)) := left i+t+1
  have pos (i) : Position W i (left i) (right i) := by
    constructor <;> dsimp only [left,right,W,layout] <;> omega
  let R := fun i => heldPart U a c o f W i ∪ heldPart T a' c' b g W i
  obtain ⟨Z,i,d,A,T,X,Y,F,small,label,ins,bars⟩ :=
    m.strip W left right pos R (fun _ _ ne => j.reserved W ne) le_rfl excluded
      (fun Z i _ h q => j.collars q (by simp only [Blocks.base,W,layout]; omega)
        (by simp only [Blocks.count,W,layout]; omega) h)
  have := W.start i
  have := W.stop i
  exact ⟨W.left i-1,left i,W.right i+1,Z,d,A,T,X,Y,F,small,by omega,by omega,label,ins,bars⟩

#print axioms width
#print axioms layout
#print axioms Chosen
#print axioms Joined.choose
end GNRS.Strip
