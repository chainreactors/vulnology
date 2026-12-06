using Microsoft.AspNetCore.Http;

namespace PublicBulletin;

public static class BulletinEndpoint
{
    public static string Method(HttpContext context) => context.Request.Method;
}
