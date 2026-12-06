namespace MaterialUnicode

def labels : List String := material% r#"["\uD800\uDC00","\udbff\uDFFF","\uD83C\uDF19","\u96ea","\\ud800\\udc00","a\"b\\c","\u0000\u0000","a\"\uD83C\uDF19\\\uD800\uDC00"]"#
def fields := material_json% r#"{"\uD83C\uDF19":"\uD83D\uDE42","\u0022":"\u005c"}"#

theorem values : labels.map (fun s => s.toList.map Char.toNat) =
    [[0x10000], [0x10ffff], [0x1f319], [0x96ea], (r#"\ud800\udc00"#.toList.map Char.toNat),
     [97,34,98,92,99], [0,0], [97,34,0x1f319,92,0x10000]] := by decide

theorem keys : fields.getObjVal? "🌙" = .ok (.str "🙂") ∧ fields.getObjVal? "\"" = .ok (.str "\\") := by
  constructor <;> rfl

#check_failure (material% r#""\uD800""# : String)
#check_failure (material% r#""\uDC00""# : String)
#check_failure (material% r#""\uD800\u0041""# : String)
#check_failure (material_json% r#"{"\ud800\udc0": 1}"#)
#check_failure (material% r#""\uD800\\uDC00""# : String)
#check_failure (material% r#""\ud800\ud80g""# : String)

end MaterialUnicode
