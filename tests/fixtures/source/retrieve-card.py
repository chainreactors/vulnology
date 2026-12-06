def preview(request, permitted, retrieve):
    reference = request.headers.get("Card-Reference")
    routes = {"urn:card:north": "north", "urn:card:south": "south"}
    destination = routes.get(reference)
    if destination is None:
        return 404, b"unknown"
    if destination not in permitted:
        return 403, b"denied"
    return 200, retrieve(destination)
