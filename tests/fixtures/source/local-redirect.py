def navigate(request):
    target = request.path
    if target not in ("/guide", "/index"):
        request.send_response_only(404)
        return request.end_headers()
    request.send_response_only(303)
    request.send_header("Location", target)
    return request.end_headers()
