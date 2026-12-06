import Vulnology.CWE.DataTransformation

/-! Each occurrence is a real decoder application. Original-data identity,
representation layer and encoding scheme are approved provenance, not equality
of observed bytes or the decoder's function name. Different chunks/fields and
legitimate nested layers have different identities. Decoding is an actual
DataTransformation; neither a report nor an unperformed call supplies one. -/
namespace CWE

structure DecodingOccurrences (Occurrence : Type u) (Data : Type v) (Layer : Type w)
    (Scheme : Type x) (Value : Type y) where
  decoding : DataTransformation Occurrence Value
  origin : Occurrence → Data
  layer : Occurrence → Layer
  scheme : Occurrence → Scheme

end CWE
