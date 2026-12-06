namespace GalleryOpening

/-- The HTTP decoder supplies every field occurrence. Upgrade/Connection tokens
are already case-folded and the key values are already strict base64-decoded. -/
structure Request where
  method : String
  httpVersion : String
  authority : String
  target : String
  upgrade : List String
  connection : List String
  versions : List String
  keys : List (List UInt8)
  origins : List String

inductive Failure where
  | requestLine | route | upgrade | version | key | origin (why : BrowserOrigin.Failure)
  deriving DecidableEq, Repr

def supported (r : Request) : Except Failure Unit := do
  if r.method != "GET" || r.httpVersion != "HTTP/1.1" then throw .requestLine
  if r.authority != "palette.example" || r.target != "/gallery" then throw .route
  if r.upgrade != ["websocket"] || !r.connection.contains "upgrade" then throw .upgrade
  if r.versions != ["13"] then throw .version
  match r.keys with
  | [key] => if key.length = 16 then pure () else throw .key
  | _ => throw .key

def approved (origin : String) : Bool := origin == "https://palette.example"

def opening (r : Request) : Except Failure String := do
  supported r
  (BrowserOrigin.check approved r.origins).mapError .origin

def normal : Request :=
  ⟨"GET", "HTTP/1.1", "palette.example", "/gallery", ["websocket"], ["keep-alive", "upgrade"], ["13"],
    [List.range 16 |>.map UInt8.ofNat], ["https://palette.example"]⟩

end GalleryOpening
