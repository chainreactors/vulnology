def handle(request, urlsplit, parse_qsl):
    query = urlsplit(request.path).query
    fields = parse_qsl(query, keep_blank_values=True, strict_parsing=True,
                      encoding="ascii", errors="strict", max_num_fields=16)
    return request.command, query, fields
