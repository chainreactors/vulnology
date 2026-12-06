def application(environ, start_response):
    try:
        caption = environ["gallery.caption"]()
    except CaptionError:
        if not environ["gallery.handle"]:
            raise
        caption = b"Caption unavailable"
    start_response("200 OK", [("Content-Type", "text/plain")])
    return [caption]
