def read_document(parser, data, audit, denied):
    def doctype(name, system_id, public_id, has_internal_subset):
        if system_id is not None or public_id is not None:
            audit("external-subset")
            raise denied("external-subset")
        audit("internal-doctype")

    def entity(*args):
        audit("entity")
        raise denied("entity")

    parser.StartDoctypeDeclHandler = doctype
    parser.EntityDeclHandler = entity
    parser.UnparsedEntityDeclHandler = entity
    parser.SkippedEntityHandler = entity
    parser.ExternalEntityRefHandler = entity
    return parser.Parse(data, True)
