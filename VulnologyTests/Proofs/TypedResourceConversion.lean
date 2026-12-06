import Vulnology.Mod.TypedResourceConversion

namespace VulnologyTests.Proofs.TypedResourceConversion

theorem case_843_to_704_refinement : (
open CWE in ∀ {Resource : Type}
  {Moment : Type} {TypeTag : Type} {Access : Type} {Request : Type} {Source : Type}
  {Result : Type} {ConversionType : Type} {resource : TypedResource Resource Moment TypeTag Access}
  {conversion : TypeConversion Request Source Result ConversionType} {original : Moment} {access : Access}
  {request : Request} {result : Result} (use : ResourceViewConversionUse Source Result Resource Access),
  IncompatibleTypedResourceAccess resource original access →
    conversion.inScope request →
      conversion.sourceType request ≠ conversion.targetType request →
        conversion.calculation.produced request result →
          (∀ (lifetime : Resource) (kind : TypedResourceOriginKind) (originalType accessedType : TypeTag)
              (current : Moment),
              resource.origin lifetime original kind originalType →
                resource.accesses access lifetime current accessedType →
                  use.sourceResource (conversion.source request) = lifetime ∧
                    use.resultResource result = Option.some lifetime ∧ use.feeds result access) →
            (∀ (lifetime : Resource) (kind : TypedResourceOriginKind) (originalType accessedType : TypeTag)
                (current : Moment),
                resource.origin lifetime original kind originalType →
                  resource.accesses access lifetime current accessedType →
                    use.sourceResource (conversion.source request) = lifetime →
                      use.resultResource result = Option.some lifetime →
                        use.feeds result access →
                          conversion.calculation.correct request result →
                            resource.compatible lifetime original originalType access accessedType) →
              IncorrectTypeConversion conversion request
) :=
@CWE.incompatibleViewAccess_with_bound_conversion_implies_incorrectTypeConversion

end VulnologyTests.Proofs.TypedResourceConversion
