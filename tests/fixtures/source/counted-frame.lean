namespace CountedFrame

abbrev Frame := UInt8 × List UInt8

def decode : List UInt8 → Option Frame
  | [] => none
  | size :: payload => some (size, payload)

def requireLength (frame : Frame) : Option (List UInt8) :=
  if frame.1.toNat = frame.2.length then some frame.2 else none

def usePayload (frame : Frame) : Option (List UInt8) := some frame.2

def readWith {m : Type → Type} [Monad m] (handle : Frame → m (Option (List UInt8))) (input : List UInt8) :
    m (Option (List UInt8)) :=
  match decode input with
  | none => pure none
  | some frame => handle frame

def read (handle : Frame → Option (List UInt8)) (input : List UInt8) : Option (List UInt8) :=
  Id.run (readWith (pure ∘ handle) input)

end CountedFrame
